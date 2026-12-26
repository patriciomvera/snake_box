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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 59929625501773) (.fork (leaf 466329117457) (leaf 70926889590849))) (.fork (leaf 16084282273381965851) (.fork (leaf 128108474212521) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (leaf 141304224768221) (.fork (leaf 62129454243881) (leaf 52615184480)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 68727329300533))) (.fork (leaf 4309325) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 5 (by decide)),⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 69826572574799) (leaf 16404059292234702979))) (.fork (leaf 140200551768223) (.fork (leaf 54516201) (leaf 132505178595529)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 105014166282395))) (.fork (leaf 57236277) (.fork (leaf 1064700371882249584611865772078) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689))) (.fork (.fork (leaf 113811198713999) (leaf 62127843434513)) (.fork (leaf 124806583574659) (leaf 4260183))))) :=
  ⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 25 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 138005018599635)))) (.fork (.fork (leaf 472101184289) (.fork (leaf 1074605100974805312646807699506) (leaf 68725987057693))) (.fork (leaf 38118957065) (.fork (leaf 120409073868827) (leaf 56728311))))) :=
  ⟨⟨⟨(monoC true 17 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 6 13 3 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 95119231787051) (.fork (leaf 836910939368709852820780105746) (leaf 139105066770555)))) (.fork (.fork (leaf 4407763) (.fork (leaf 124807926014083) (leaf 57731273482311))) (.fork (.fork (leaf 452503003883) (leaf 601)) (.fork (leaf 4506095) (leaf 467537224469))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 85218258280467) (leaf 67627146567755))) (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 69823350956079)))) (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985))) (.fork (leaf 89618989211651) (.fork (leaf 96211495673899) (leaf 4538837))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 19 38 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 8 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 42817151055) (leaf 35737953542185))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275)))) (.fork (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 99509627953203))) (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 69826438094895) (leaf 102815008776219))))) :=
  ⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4563499) (leaf 54696447))) (.fork (leaf 132505178579145) (.fork (leaf 105015642808487) (leaf 58384681)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 51809779796) (leaf 55450203))) (.fork (leaf 42334217805837) (.fork (leaf 435992208065) (leaf 57285435))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456857) (leaf 56367819))) (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341)))) (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 476933612333))) (.fork (leaf 70927023808577) (.fork (leaf 15976165094388424707) (leaf 70925010280529))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (leaf 131406606508239) (.fork (leaf 139104664330421) (leaf 112707257344075)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (leaf 450892194535) (.fork (leaf 4571561) (leaf 139105067229307))))) :=
  ⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 111, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 13 26 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 49796268086) (leaf 4538769))) (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 112706183635021)))) (.fork (.fork (leaf 4407791) (.fork (leaf 57056031) (leaf 70926889525313))) (.fork (.fork (leaf 15940131898786537499) (leaf 18143082831881)) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 846815668756404478286534066198) (leaf 4440533))) (.fork (leaf 66527500754985) (.fork (leaf 55614063) (leaf 42682916941)))) (.fork (.fork (leaf 53565813) (.fork (leaf 4424177) (leaf 88521357598865))) (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 2 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107211712913411) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))) (.fork (leaf 69826438291535) (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 56548065) (leaf 54663675))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(monoC true 11 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 42334217707533) (leaf 623))) (.fork (leaf 53205321) (.fork (leaf 53330676293661) (leaf 105014032031895)))) (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4227437) (leaf 4473321))) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 461496689413) (leaf 42686259806))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 3 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023349823) (.fork (leaf 444985893593) (leaf 4489679))) (.fork (leaf 44535388905489) (.fork (leaf 100617059377319) (leaf 58203051)))) (.fork (.fork (leaf 4334095) (.fork (leaf 131403384971431) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 69826975162455) (leaf 57662313))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (leaf 464852542219) (.fork (leaf 48051224604) (leaf 127008828317795)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 4292907) (leaf 137997233119323))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 4276565))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 22 44 9 (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 70926889607261) (leaf 688339998553290462583100424198))) (.fork (leaf 117111747322053) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 57105189))) (.fork (leaf 131403384741935) (.fork (leaf 35737416622125) (leaf 15940171481205268579))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),⟨(monoC true 2 1 (by decide)),(monoC true 24 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56187573) (.fork (leaf 443643552467) (leaf 124805644050563))) (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725)))) (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 4588017))) (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297))))) :=
  ⟨⟨⟨(monoC true 19 8 (by decide)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332555767837) (.fork (leaf 4432411) (leaf 4456905))) (.fork (leaf 16228415060087103611) (.fork (leaf 120406926319643) (leaf 464449839883)))) (.fork (.fork (leaf 4325697) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (.fork (leaf 137997098901619) (leaf 58384693)) (.fork (leaf 52212482138) (leaf 56630687948871))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(endC h 25 true (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 631) (.fork (leaf 110511187435657) (leaf 437334549187))) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4506031) (leaf 18143888236565)))) (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 138004481728715) (leaf 105015642808479))) (.fork (leaf 124801482776611) (.fork (leaf 132505178595533) (leaf 58399683))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 140204578824383) (leaf 70927023611969))) (.fork (leaf 85214097530891) (.fork (leaf 132506789388457) (leaf 112711552868493)))) (.fork (.fork (leaf 53959077) (.fork (leaf 4211023) (leaf 473577759523))) (.fork (.fork (leaf 99517816021045) (leaf 583)) (.fork (leaf 101716972740661) (leaf 56908557))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105)))) (.fork (.fork (leaf 140204713140347) (.fork (leaf 4506001) (leaf 593))) (.fork (leaf 138003407855771) (.fork (leaf 1223161534459014884902752075886) (leaf 4432411))))) :=
  ⟨⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16079778123998781467) (.fork (leaf 101716973658265) (leaf 665))) (.fork (leaf 35738356211759) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4424149) (.fork (leaf 69827243729007) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 35737953558581) (leaf 437603017411))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121509793341517) (.fork (leaf 57449295) (leaf 80823433846787))) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 132507057627309) (leaf 56531679)))) (.fork (.fork (leaf 4309265) (.fork (leaf 54532587) (leaf 1044890913106887354177939357734))) (.fork (leaf 72019286728707) (.fork (leaf 103915460059181) (leaf 138004481663099))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227373) (.fork (leaf 134705007239381) (leaf 55401045))) (.fork (leaf 615) (.fork (leaf 767577834835439090877182820374) (leaf 35736342732817)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 1064700371365736244199323451438) (leaf 35737416605737))) (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 44533509398537) (leaf 139100905971885))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183))) (.fork (leaf 4407759) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (leaf 4301323) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 645) (leaf 70926620696633))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53778831) (.fork (leaf 29140078370853) (leaf 138005018599603))) (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 569)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4587977) (leaf 464718308107))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))))) :=
  ⟨⟨⟨(monoC true 6 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 48934106603603) (leaf 58384717))) (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 98416693764227)))) (.fork (.fork (leaf 55253571) (.fork (leaf 40669405231) (leaf 52822711))) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 105015105675311))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 14 6 (by decide)),⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926620958785) (.fork (leaf 67627146567723) (leaf 16408510665058967587))) (.fork (leaf 56171187) (.fork (leaf 4260193) (leaf 443509318355)))) (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 61026049810447) (leaf 639))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨(monoC true 19 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 955748349207967563039883952259))) (.fork (leaf 4325661) (.fork (leaf 136904835801289) (leaf 16480616639220310139)))) (.fork (.fork (leaf 120407194820635) (.fork (leaf 46843117578) (leaf 4260161))) (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 4260177))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 58384685) (leaf 51944013910))) (.fork (leaf 53330676293649) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)))) (.fork (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 461765157637) (leaf 124802288115811)) (.fork (leaf 445254361817) (leaf 114912858317001))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),⟨(endC h 21 true (by decide)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58383297) (.fork (leaf 96214716899343) (leaf 70927023743073))) (.fork (leaf 15971660945005240323) (.fork (leaf 55958169) (leaf 4210959)))) (.fork (.fork (leaf 653) (.fork (leaf 111610833232003) (leaf 53942691))) (.fork (leaf 56628003282983) (.fork (leaf 134705544077493) (leaf 4596271))))) :=
  ⟨⟨⟨(monoC true 31 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),⟨(monoC true 18 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (leaf 137996964552795) (.fork (leaf 58384743) (leaf 1054795642494563965795006758954)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 4325755) (leaf 4596271))) (.fork (leaf 4571537) (.fork (leaf 452368769771) (leaf 103915996749877))))) :=
  ⟨⟨⟨(monoC true 23 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),⟨(incC true 14 28 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 599) (.fork (leaf 112707257376845) (leaf 96218475782191))) (.fork (leaf 70926889394241) (.fork (leaf 67627280851043) (leaf 15935627749403353115)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 26939175854089))) (.fork (leaf 671) (.fork (leaf 69823350956087) (leaf 54122937))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 4473301))) (.fork (leaf 118211393167559) (.fork (leaf 455590388467) (leaf 5218380)))) (.fork (.fork (leaf 53582199) (.fork (leaf 470758843163) (leaf 67626341195803))) (.fork (.fork (leaf 89620063739907) (leaf 4227357)) (.fork (leaf 16476099295160590435) (leaf 139104127393965))))) :=
  ⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel)),⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 3 (by decide)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577486363) (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552))) (.fork (leaf 54680061) (.fork (leaf 831958574674898568059919368264) (leaf 58384669)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4309293) (leaf 4268551))) (.fork (leaf 56630151028807) (.fork (leaf 55433817) (leaf 24740957888517))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 11 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41877512257) (.fork (leaf 1178595087991454503742496538716) (leaf 435857973953))) (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 35737416605713)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 56351433) (leaf 5218911))) (.fork (.fork (leaf 113811198828687) (leaf 54335955)) (.fork (leaf 476799378221) (leaf 70927023808625))))) :=
  ⟨⟨⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 440690401997))) (.fork (leaf 69826975162423) (.fork (leaf 472369652513) (leaf 68725718491165)))) (.fork (.fork (leaf 38655893521) (.fork (leaf 132507191861423) (leaf 127008828055651))) (.fork (leaf 55024167) (.fork (leaf 4309291) (leaf 4276563))))) :=
  ⟨⟨⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 139103053717709)))) (.fork (.fork (leaf 4227441) (.fork (leaf 88521357615255) (leaf 467805692693))) (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 96217938927759))) (.fork (leaf 124805778268291) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 66524279119913) (.fork (leaf 53746059) (leaf 4424141))) (.fork (leaf 40133315338245) (.fork (leaf 4473289) (leaf 16223910910703919227))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),⟨(monoC true 6 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (leaf 133606032564323) (.fork (leaf 132505178579089) (leaf 137997098901611)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 1158778375661147563935220793428) (leaf 128108608643239))) (.fork (leaf 42414448713) (.fork (leaf 53401953) (leaf 16512158879041675419))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(monoC true 4 3 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 56498907) (leaf 4227345))) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (leaf 37933755179011) (.fork (leaf 55990941) (leaf 35738221977645))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 57826173) (leaf 134702322065461))) (.fork (leaf 466194883345) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (leaf 139105066262651) (.fork (leaf 4456873) (leaf 70925010083873))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 89619526868995))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 23 47 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (leaf 463107498759) (.fork (leaf 1044890913106860332580175134758) (leaf 58384657)))) (.fork (.fork (leaf 72020360470531) (.fork (leaf 95119232573485) (leaf 138004481400955))) (.fork (leaf 4243757) (.fork (leaf 4260119) (leaf 886434585716887172541300916262))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 24740957921293))) (.fork (leaf 4555189) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 53188935) (.fork (leaf 4334095) (leaf 87421577519247))) (.fork (.fork (leaf 57252663) (leaf 120406925860891)) (.fork (leaf 901291679798411096616602468428) (leaf 16512123694669062235))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 3 1 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56335047) (.fork (leaf 5014111) (leaf 54319569))) (.fork (leaf 4456911) (.fork (leaf 125906229502117) (leaf 476665144109)))) (.fork (.fork (leaf 96210421866511) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (leaf 4473271) (.fork (leaf 43354087511) (leaf 440556167885))))) :=
  ⟨⟨⟨(monoC true 20 6 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 827006209981051255601953849358))) (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837)))) (.fork (.fork (leaf 38521659407) (.fork (leaf 133606166782051) (leaf 54893079))) (.fork (.fork (leaf 4243755) (leaf 137997233119339)) (.fork (leaf 4211027) (leaf 58384719))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578791547) (.fork (leaf 4473299) (leaf 70926889607277))) (.fork (leaf 688339999733882083300511727622) (.fork (leaf 124808731320451) (leaf 116008879808643)))) (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (leaf 4972590) (.fork (leaf 467671458581) (leaf 131404458745903))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 26941189365801) (.fork (leaf 70926084087873) (leaf 62129722662957))) (.fork (leaf 16404006515675783203) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (leaf 54155709) (.fork (leaf 1143923699357457876775989264462) (leaf 4465183))) (.fork (leaf 96210421899279) (.fork (leaf 53689057392) (leaf 455858856691))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 8 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (leaf 66524816023605) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 54712833))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233135739) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))) (.fork (leaf 100615985504407) (.fork (leaf 42280214599) (leaf 4260151)))) (.fork (.fork (leaf 4440541) (.fork (leaf 92919001391241) (leaf 53385567))) (.fork (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766)) (.fork (leaf 70926620958809) (leaf 16223858129850556443))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (leaf 53331750363153) (.fork (leaf 478275953455) (leaf 7147429601283)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 70927023743041) (leaf 85214097530899))) (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 4260111))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101717107974297) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 140203773255855) (leaf 466060649233)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 4407723))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 50064736314))) (.fork (leaf 85222151577731) (.fork (leaf 40266702889) (leaf 57072417)))) (.fork (.fork (leaf 131403384938543) (.fork (leaf 66526963769429) (leaf 70926621089889))) (.fork (leaf 56154801) (.fork (leaf 44531361898505) (leaf 45099130993))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 19 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443375084243) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436))) (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (.fork (leaf 97318390276241) (leaf 67626072694811)) (.fork (leaf 119311307448473) (leaf 107212249784323))))) :=
  ⟨⟨⟨(incC true 8 16 3 (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243741) (.fork (leaf 4211019) (leaf 87421577420827))) (.fork (leaf 127008827564131) (.fork (leaf 46574649350) (leaf 447939044063)))) (.fork (.fork (leaf 625) (.fork (leaf 130306155323469) (leaf 67627817787491))) (.fork (leaf 128107668906181) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel)),⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 445120127705) (.fork (leaf 4538831) (leaf 53331750395921))) (.fork (leaf 58219437) (.fork (leaf 96211495673871) (leaf 70927023808609)))) (.fork (.fork (leaf 649) (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (leaf 112706183602251))))) :=
  ⟨⟨⟨(incC true 9 19 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 58384737) (.fork (leaf 138005018534011) (leaf 125908377215173))) (.fork (leaf 69825364418639) (.fork (leaf 4260209) (leaf 112707257475149))))) :=
  ⟨⟨⟨(monoC true 23 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 47 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88521357615247) (.fork (leaf 68726792429613) (leaf 46173003905))) (.fork (leaf 443777786579) (.fork (leaf 53331750412305) (leaf 124806046703747)))) (.fork (.fork (leaf 58039191) (.fork (leaf 4268551) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 4440525)) (.fork (leaf 57629541) (leaf 53332555702301))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 11 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4506057) (leaf 120406926254107))) (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 47380054034)))) (.fork (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))) (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 34637770743847) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991))) (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 112713163448397)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 1228113899115955198962762645616) (leaf 4489631))) (.fork (.fork (leaf 57432909) (leaf 4571567)) (.fork (leaf 99517815234611) (leaf 51129505521691))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 16408563441617887363) (leaf 56515293))) (.fork (leaf 4260113) (.fork (leaf 140200551833759) (leaf 54499815)))) (.fork (.fork (leaf 7129) (.fork (leaf 70926889590881) (leaf 85218258296859))) (.fork (leaf 106115288703129) (.fork (leaf 33538661785629) (leaf 53975463))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩,⟨⟨(limitC h true),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473711993635) (.fork (leaf 103916265447477) (leaf 4227381))) (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 4276581)))) (.fork (.fork (leaf 49259331630) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨(incC true 28 56 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 59929625501773) (.fork (leaf 466329117457) (leaf 70926889590849))) (.fork (leaf 16084282273381965851) (.fork (leaf 128108474212521) (leaf 56007327))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (leaf 141304224768221) (.fork (leaf 62129454243881) (leaf 52615184480)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 68727329300533))) (.fork (leaf 4309325) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 69826572574799) (leaf 16404059292234702979))) (.fork (leaf 140200551768223) (.fork (leaf 54516201) (leaf 132505178595529)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 105014166282395))) (.fork (leaf 57236277) (.fork (leaf 1064700371882249584611865772078) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689))) (.fork (.fork (leaf 113811198713999) (leaf 62127843434513)) (.fork (leaf 124806583574659) (leaf 4260183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 138005018599635)))) (.fork (.fork (leaf 472101184289) (.fork (leaf 1074605100974805312646807699506) (leaf 68725987057693))) (.fork (leaf 38118957065) (.fork (leaf 120409073868827) (leaf 56728311))))) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 95119231787051) (.fork (leaf 836910939368709852820780105746) (leaf 139105066770555)))) (.fork (.fork (leaf 4407763) (.fork (leaf 124807926014083) (leaf 57731273482311))) (.fork (.fork (leaf 452503003883) (leaf 601)) (.fork (leaf 4506095) (leaf 467537224469)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 85218258280467) (leaf 67627146567755))) (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 69823350956079)))) (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985))) (.fork (leaf 89618989211651) (.fork (leaf 96211495673899) (leaf 4538837))))) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 42817151055) (leaf 35737953542185))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275)))) (.fork (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 99509627953203))) (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 69826438094895) (leaf 102815008776219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4563499) (leaf 54696447))) (.fork (leaf 132505178579145) (.fork (leaf 105015642808487) (leaf 58384681)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 51809779796) (leaf 55450203))) (.fork (leaf 42334217805837) (.fork (leaf 435992208065) (leaf 57285435))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456857) (leaf 56367819))) (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341)))) (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 476933612333))) (.fork (leaf 70927023808577) (.fork (leaf 15976165094388424707) (leaf 70925010280529)))))) (.fork (.fork (.fork (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (leaf 131406606508239) (.fork (leaf 139104664330421) (leaf 112707257344075)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (leaf 450892194535) (.fork (leaf 4571561) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 49796268086) (leaf 4538769))) (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 112706183635021)))) (.fork (.fork (leaf 4407791) (.fork (leaf 57056031) (leaf 70926889525313))) (.fork (.fork (leaf 15940131898786537499) (leaf 18143082831881)) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 846815668756404478286534066198) (leaf 4440533))) (.fork (leaf 66527500754985) (.fork (leaf 55614063) (leaf 42682916941)))) (.fork (.fork (leaf 53565813) (.fork (leaf 4424177) (leaf 88521357598865))) (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 107211712913411) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))) (.fork (leaf 69826438291535) (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 56548065) (leaf 54663675))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454)))))) (.fork (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 42334217707533) (leaf 623))) (.fork (leaf 53205321) (.fork (leaf 53330676293661) (leaf 105014032031895)))) (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4227437) (leaf 4473321))) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 461496689413) (leaf 42686259806))))) (.fork (.fork (.fork (leaf 70927023349823) (.fork (leaf 444985893593) (leaf 4489679))) (.fork (leaf 44535388905489) (.fork (leaf 100617059377319) (leaf 58203051)))) (.fork (.fork (leaf 4334095) (.fork (leaf 131403384971431) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 69826975162455) (leaf 57662313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (leaf 464852542219) (.fork (leaf 48051224604) (leaf 127008828317795)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 4292907) (leaf 137997233119323))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 4276565))))) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 70926889607261) (leaf 688339998553290462583100424198))) (.fork (leaf 117111747322053) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 57105189))) (.fork (leaf 131403384741935) (.fork (leaf 35737416622125) (leaf 15940171481205268579)))))) (.fork (.fork (.fork (.fork (leaf 56187573) (.fork (leaf 443643552467) (leaf 124805644050563))) (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725)))) (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 4588017))) (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 53332555767837) (.fork (leaf 4432411) (leaf 4456905))) (.fork (leaf 16228415060087103611) (.fork (leaf 120406926319643) (leaf 464449839883)))) (.fork (.fork (leaf 4325697) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (.fork (leaf 137997098901619) (leaf 58384693)) (.fork (leaf 52212482138) (leaf 56630687948871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (.fork (leaf 110511187435657) (leaf 437334549187))) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4506031) (leaf 18143888236565)))) (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 138004481728715) (leaf 105015642808479))) (.fork (leaf 124801482776611) (.fork (leaf 132505178595533) (leaf 58399683))))) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 140204578824383) (leaf 70927023611969))) (.fork (leaf 85214097530891) (.fork (leaf 132506789388457) (leaf 112711552868493)))) (.fork (.fork (leaf 53959077) (.fork (leaf 4211023) (leaf 473577759523))) (.fork (.fork (leaf 99517816021045) (leaf 583)) (.fork (leaf 101716972740661) (leaf 56908557)))))) (.fork (.fork (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105)))) (.fork (.fork (leaf 140204713140347) (.fork (leaf 4506001) (leaf 593))) (.fork (leaf 138003407855771) (.fork (leaf 1223161534459014884902752075886) (leaf 4432411))))) (.fork (.fork (.fork (leaf 16079778123998781467) (.fork (leaf 101716973658265) (leaf 665))) (.fork (leaf 35738356211759) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4424149) (.fork (leaf 69827243729007) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 35737953558581) (leaf 437603017411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793341517) (.fork (leaf 57449295) (leaf 80823433846787))) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 132507057627309) (leaf 56531679)))) (.fork (.fork (leaf 4309265) (.fork (leaf 54532587) (leaf 1044890913106887354177939357734))) (.fork (leaf 72019286728707) (.fork (leaf 103915460059181) (leaf 138004481663099))))) (.fork (.fork (.fork (leaf 4227373) (.fork (leaf 134705007239381) (leaf 55401045))) (.fork (leaf 615) (.fork (leaf 767577834835439090877182820374) (leaf 35736342732817)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 1064700371365736244199323451438) (leaf 35737416605737))) (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 44533509398537) (leaf 139100905971885)))))) (.fork (.fork (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183))) (.fork (leaf 4407759) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (leaf 4301323) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 645) (leaf 70926620696633))))) (.fork (.fork (.fork (leaf 53778831) (.fork (leaf 29140078370853) (leaf 138005018599603))) (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 569)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4587977) (leaf 464718308107))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 48934106603603) (leaf 58384717))) (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 98416693764227)))) (.fork (.fork (leaf 55253571) (.fork (leaf 40669405231) (leaf 52822711))) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 105015105675311))))) (.fork (.fork (.fork (leaf 70926620958785) (.fork (leaf 67627146567723) (leaf 16408510665058967587))) (.fork (leaf 56171187) (.fork (leaf 4260193) (leaf 443509318355)))) (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 61026049810447) (leaf 639)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 955748349207967563039883952259))) (.fork (leaf 4325661) (.fork (leaf 136904835801289) (leaf 16480616639220310139)))) (.fork (.fork (leaf 120407194820635) (.fork (leaf 46843117578) (leaf 4260161))) (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 4260177))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 58384685) (leaf 51944013910))) (.fork (leaf 53330676293649) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)))) (.fork (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 461765157637) (leaf 124802288115811)) (.fork (leaf 445254361817) (leaf 114912858317001)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58383297) (.fork (leaf 96214716899343) (leaf 70927023743073))) (.fork (leaf 15971660945005240323) (.fork (leaf 55958169) (leaf 4210959)))) (.fork (.fork (leaf 653) (.fork (leaf 111610833232003) (leaf 53942691))) (.fork (leaf 56628003282983) (.fork (leaf 134705544077493) (leaf 4596271))))) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (leaf 137996964552795) (.fork (leaf 58384743) (leaf 1054795642494563965795006758954)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 4325755) (leaf 4596271))) (.fork (leaf 4571537) (.fork (leaf 452368769771) (leaf 103915996749877)))))) (.fork (.fork (.fork (.fork (leaf 599) (.fork (leaf 112707257376845) (leaf 96218475782191))) (.fork (leaf 70926889394241) (.fork (leaf 67627280851043) (leaf 15935627749403353115)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 26939175854089))) (.fork (leaf 671) (.fork (leaf 69823350956087) (leaf 54122937))))) (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 4473301))) (.fork (leaf 118211393167559) (.fork (leaf 455590388467) (leaf 5218380)))) (.fork (.fork (leaf 53582199) (.fork (leaf 470758843163) (leaf 67626341195803))) (.fork (.fork (leaf 89620063739907) (leaf 4227357)) (.fork (leaf 16476099295160590435) (leaf 139104127393965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577486363) (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552))) (.fork (leaf 54680061) (.fork (leaf 831958574674898568059919368264) (leaf 58384669)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4309293) (leaf 4268551))) (.fork (leaf 56630151028807) (.fork (leaf 55433817) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 41877512257) (.fork (leaf 1178595087991454503742496538716) (leaf 435857973953))) (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 35737416605713)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 56351433) (leaf 5218911))) (.fork (.fork (leaf 113811198828687) (leaf 54335955)) (.fork (leaf 476799378221) (leaf 70927023808625)))))) (.fork (.fork (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 440690401997))) (.fork (leaf 69826975162423) (.fork (leaf 472369652513) (leaf 68725718491165)))) (.fork (.fork (leaf 38655893521) (.fork (leaf 132507191861423) (leaf 127008828055651))) (.fork (leaf 55024167) (.fork (leaf 4309291) (leaf 4276563))))) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 139103053717709)))) (.fork (.fork (leaf 4227441) (.fork (leaf 88521357615255) (leaf 467805692693))) (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 96217938927759))) (.fork (leaf 124805778268291) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 66524279119913) (.fork (leaf 53746059) (leaf 4424141))) (.fork (leaf 40133315338245) (.fork (leaf 4473289) (leaf 16223910910703919227))))) (.fork (.fork (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (leaf 133606032564323) (.fork (leaf 132505178579089) (leaf 137997098901611)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 1158778375661147563935220793428) (leaf 128108608643239))) (.fork (leaf 42414448713) (.fork (leaf 53401953) (leaf 16512158879041675419)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 56498907) (leaf 4227345))) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (leaf 37933755179011) (.fork (leaf 55990941) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 57826173) (leaf 134702322065461))) (.fork (leaf 466194883345) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (leaf 139105066262651) (.fork (leaf 4456873) (leaf 70925010083873))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 89619526868995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (leaf 463107498759) (.fork (leaf 1044890913106860332580175134758) (leaf 58384657)))) (.fork (.fork (leaf 72020360470531) (.fork (leaf 95119232573485) (leaf 138004481400955))) (.fork (leaf 4243757) (.fork (leaf 4260119) (leaf 886434585716887172541300916262))))) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 24740957921293))) (.fork (leaf 4555189) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 53188935) (.fork (leaf 4334095) (leaf 87421577519247))) (.fork (.fork (leaf 57252663) (leaf 120406925860891)) (.fork (leaf 901291679798411096616602468428) (leaf 16512123694669062235)))))) (.fork (.fork (.fork (.fork (leaf 56335047) (.fork (leaf 5014111) (leaf 54319569))) (.fork (leaf 4456911) (.fork (leaf 125906229502117) (leaf 476665144109)))) (.fork (.fork (leaf 96210421866511) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (leaf 4473271) (.fork (leaf 43354087511) (leaf 440556167885))))) (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 827006209981051255601953849358))) (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837)))) (.fork (.fork (leaf 38521659407) (.fork (leaf 133606166782051) (leaf 54893079))) (.fork (.fork (leaf 4243755) (leaf 137997233119339)) (.fork (leaf 4211027) (leaf 58384719))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578791547) (.fork (leaf 4473299) (leaf 70926889607277))) (.fork (leaf 688339999733882083300511727622) (.fork (leaf 124808731320451) (leaf 116008879808643)))) (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (leaf 4972590) (.fork (leaf 467671458581) (leaf 131404458745903))))) (.fork (.fork (.fork (leaf 26941189365801) (.fork (leaf 70926084087873) (leaf 62129722662957))) (.fork (leaf 16404006515675783203) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (leaf 54155709) (.fork (leaf 1143923699357457876775989264462) (leaf 4465183))) (.fork (leaf 96210421899279) (.fork (leaf 53689057392) (leaf 455858856691)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (leaf 66524816023605) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 54712833))))) (.fork (.fork (.fork (leaf 137997233135739) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))) (.fork (leaf 100615985504407) (.fork (leaf 42280214599) (leaf 4260151)))) (.fork (.fork (leaf 4440541) (.fork (leaf 92919001391241) (leaf 53385567))) (.fork (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766)) (.fork (leaf 70926620958809) (leaf 16223858129850556443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (leaf 53331750363153) (.fork (leaf 478275953455) (leaf 7147429601283)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 70927023743041) (leaf 85214097530899))) (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 4260111))))) (.fork (.fork (.fork (leaf 101717107974297) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 140203773255855) (leaf 466060649233)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 50064736314))) (.fork (leaf 85222151577731) (.fork (leaf 40266702889) (leaf 57072417)))) (.fork (.fork (leaf 131403384938543) (.fork (leaf 66526963769429) (leaf 70926621089889))) (.fork (leaf 56154801) (.fork (leaf 44531361898505) (leaf 45099130993))))) (.fork (.fork (.fork (leaf 443375084243) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436))) (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (.fork (leaf 97318390276241) (leaf 67626072694811)) (.fork (leaf 119311307448473) (leaf 107212249784323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (.fork (leaf 4211019) (leaf 87421577420827))) (.fork (leaf 127008827564131) (.fork (leaf 46574649350) (leaf 447939044063)))) (.fork (.fork (leaf 625) (.fork (leaf 130306155323469) (leaf 67627817787491))) (.fork (leaf 128107668906181) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 445120127705) (.fork (leaf 4538831) (leaf 53331750395921))) (.fork (leaf 58219437) (.fork (leaf 96211495673871) (leaf 70927023808609)))) (.fork (.fork (leaf 649) (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (leaf 112706183602251)))))) (.fork (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 58384737) (.fork (leaf 138005018534011) (leaf 125908377215173))) (.fork (leaf 69825364418639) (.fork (leaf 4260209) (leaf 112707257475149))))) (.fork (.fork (.fork (leaf 88521357615247) (.fork (leaf 68726792429613) (leaf 46173003905))) (.fork (leaf 443777786579) (.fork (leaf 53331750412305) (leaf 124806046703747)))) (.fork (.fork (leaf 58039191) (.fork (leaf 4268551) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 4440525)) (.fork (leaf 57629541) (leaf 53332555702301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4506057) (leaf 120406926254107))) (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 47380054034)))) (.fork (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))) (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))))) (.fork (.fork (.fork (leaf 34637770743847) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991))) (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 112713163448397)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 1228113899115955198962762645616) (leaf 4489631))) (.fork (.fork (leaf 57432909) (leaf 4571567)) (.fork (leaf 99517815234611) (leaf 51129505521691)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 16408563441617887363) (leaf 56515293))) (.fork (leaf 4260113) (.fork (leaf 140200551833759) (leaf 54499815)))) (.fork (.fork (leaf 7129) (.fork (leaf 70926889590881) (leaf 85218258296859))) (.fork (leaf 106115288703129) (.fork (leaf 33538661785629) (leaf 53975463))))) (.fork (.fork (.fork (leaf 473711993635) (.fork (leaf 103916265447477) (leaf 4227381))) (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 4276581)))) (.fork (.fork (leaf 49259331630) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,120129755602808163110929,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,15575365796859949,198069007849241469819353306711420375086,293691324575685899065857497704298160646143447110,127596536662731886667,64095750325580225478420028559439,3961659608259595000986059673681,293746281537079174980167338860498580902307270748,127596536630518583395,116292382422731106390116,8451416384296620163979120743,8448998237509485726276882538,2520761214370643857659362973193361171407852240965759,8451416384296690532723298433,8427238163070387895835660418,559878120757257931113495510918467745,293691575023507952876566606748009230427547078823,126803903128046244017,147384471730,78929162243978103665840319288393709218534827495607,284473939940964259350765551810427064512,8212023098997335974059544770,8151540208451297402940133571,122692978674097197252,8313575523995877288760840397,3347527697054273456135469600975,3822993396831870252159535780048,36775956689,38386766034,38923702483,40534511828,43219194069,44830003414,45366939863,49125495000,51273240793,51810177242,53420986587,53957923036,54494859485,55568732382,56105668831,56642605280,57179541729,57716478178,58253414627,59327287524,62548906213,64159715558,64696652007,68992143592,170744811753,64987767121915256146639552876778,1901354979563,1907260625132,127989809984170758382,70363113224314126759650880491760,70363060031578063471875343061240,15624128417435897,15575371702440186,1038482444534174224814333,8451416384314775299976958233,303476245283290184458277150,64095780548725715844149396214047,14334971185565991,1761687081258,166412478612810452145411100235202370829531477057168826536252,104190723624094285271358,122688147776,170726461761,150605435202,145238757701,146312433990,86238722273439383881367815941645631050595296612687,147384996176,64095819234351943512282986811729,281811021314179117142555161706762604882,144700641619,89162127092199142983820118694836879882904552083799,133426352472,37971087502987729356439623719227740,114098213213,121467850038112489822,8151566181466953185988809056,8151556441586082267345555811,118260847290719539557,121467608145554379115,117432083801528930672,1546346762942753162776418475827936876466547,64908623165520406446452809338982772,4586566354429101257452281882572462297491,2463393257464575977720333305044820513088498160472483,8153984033592630577723019686,125910553000,89161234958923429303961611988374793111188594626989,8560440773122258826367439282,106551312390378294972851,146850484660,150606221750,967166779398174318821544380,1840079802813,959924146214113622600290751,35966590740358935535379487078404937140507072,36206149526671276213657702802036901961372098,36445708312983616891935918525668866782237124,36565487706139787231075026387484849192669637,7356828727185507732824659269435200897831558848760349331911,1906829233628789268760224428599329563179497323753771467,3644632100508856551023087981004,300614911058226606907760335218533840786827612623,328339924373105307060460657119346495952,166441961217885662628354455330520731899945145062795853795800,69471743202997441995268015886811,89162127092199144606650601701643293897115918668254,8482855539588811134073934305,15324652449206754,15271869448294883,1797660381670,1803565961703,15320253865824744,1627992600689335654231030311043307980591598,37808897559263344393583656522289650,168619478148224339298516452965418040883307935615764500910591]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 17696030258740180354108607505006834943295961519887827741401598200847793819349241972918212857503600924814501993203375215855561934214872507373169783295348593206267270089960726136556235148581561070351872796920845302209686805576884246387207807431154568880419572381432606360733629556198695520422345498095494457582305463663110316064868946005752658481718694199113740850543836786648121441785609115841945803153716519443173070008289614557182060585359086597062350267077662896786456808592324386818413796114514388612977046412616276162980145011315663843212194934381846506048811480796747593125133547104843663946549975944280998054291525046003315118505737282075575338251045453911805113746848899483904310586080339441319847035491227263999211928875858241137864295128220229348458311956583788098910306068362125105244847464880727553356871843166930010639524893066288509754030171237956363308334710740251276950675312532050820784149462207742176853328468402654198277631065306235751275644506591360285974022085151309578947504804737871825555073330590122969514698627677984363236941182476898154553541075764022452110784711637635928411433140779595047501228910257666431022704002612075598008906336140622907894415376258199814642525329739349705882668417287760512368111597720061294791150676909935549580404104504833283743860295549868741727884141475253412015518027537192099428789940763964155851076097678099270174717465925290785720195258642162427046944199332254115326182603086620252165193620094725488770627847531654414389046675376802565853421925245509640073502882144757949017441813752091027631295684685939400373458061302510402751285786797088683599244852556502650635240652676823187864666961807883131354082896165742018080883993807231213959881380785551430927450191998616965280396664429107250879267452895447631991770974871104652104241216113247340837021541033995981216739209715954236139738746242267226910313009108384742225135850436655131115879756126378315667530494376300242809847283314807035645067761373002140392864282715432918104877910755607073486715127187991583607508362888918373432509007825291196553015246364437385203657353459914726946519843760322647684281237640298744639324098583713971289847300396202456625601337138017364941613990383115947531228458781325998155665720411642795079877108691343081310001810137709790565420119919576850464300235581378848330948186125949065959001299655818967831128040972912362305973157296743262722433551526735221173846188961343738480989825914169700872722489656923389240544548432101191095183619926459398653763931457253546852346023051773443812928991170267539153652701402096827199337792885433624299068086764115812042189210918234564664318362331216808477101531980724999572912054701580238457974228738751513828827393992729645888760829541687971925695240000123674963449837180956790986970812019078563155023338439287793130869473674646566512387508320773664155953732569037601075451841557424826396852994571211563885510830091669212343252113243122877527194010694997160070663592061690890590824545070726175481481656338929243790114096836027042120186001035320793177581782061401568225240311826278897457813978692541176152626119098127070053096802522081418311452788298216409829469459459298976189973963391230949520738836067594544116494386415017063296273115309856919338)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [66777521439370740430017735266819,1031704150026294503215622,69236481321630906087779769586185,145237709322,1798198039052,14832005203464718,547203061275896808066843203653702166,1798735696407,311057201673539447808240220712296157721,34123388372271107203723952561699037914987507476098198486125142456796146719466754532514773384838192384205842911828,148997968477,1381329127052440457624623583008926647877389731946352713752285795,122729011869162672740,567164715057864448183450861143331430,125106960857369154156,133427401325,1846523040366,1852427899504,1025170976152472486154871,121503641340619854456,1834710438521,306806014093868873628156406454549713856738529916,20589403064082991154012231945250448887428264634657444504,212692056859965926832136634949943956121,14273516946293259086010584279528835971925578396,15478992077165215,1028742545615871454319266,1025495918658898573234851,1022249291701925692150436,563431424614224687347546351240843976,15223485031092937,14682453367886667,1786386158412,68582181650294113234963441652558,226584673621691683746821870342397648512629956509507653421853428260735146075263840801837474557629299,8451718616184010128357430133,221991542277332229503931462791377130359,765278711016490856873537341710596357533554747779460711982650710826946467399855187138197849539021112466382778480218672685606503984864494302106623]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5212894268646856899697010832183332535177898737904776996020848554502259855997751752237041322521496690354555066299481182847931647368036501435947607734002641144421638736906149980280361881823038590612091022013351818401426452624888549850301182607603546729037582439616560787301345143434110491116061586628709663101806668632596506949237072635108400512987088734834970900384981637696194829093869743549998120767725054236436416830672048461609743641442023366529922399926616662972922494692462192807643051498767164740917811260941640598708449926714155552278260861483212309189055589815903080630527541897722802023978441854518681076900310125411534004874621159578182599517676341259844489938300128239761991891658780219742927384318639523248900000783169706768129968453172050876234854329977191129599445118434491018117098357892916053520090799241053761533991134894580340239545185178584102824117491942508339621943329300088336343017540623185755312223363100368706233902787995108990946223419712054546182084043299422932878072365473193648200650408882898009002678123788144634113800590287702699999165511733790491439001349794836377007308531869889192553970822200094280387559930121805991092705230690493232010639311736264129966921149717313260155069133121608195853062993469399980598546844645050105759301177004878929184888941805514541821140186987087641405774677270955854659221623154682583458956098075130736838588109622988341575068589605948267713556098489729973935120697641588306962922753635198389004658866441704476977201251838782622023017529377865179387401421765469587104056160940666929730564349291231021728397476337814502452760854980626356758585532050467625101285272417801936012998088171325476224853118509892161420685986236007701319228538301786617647467375439270483702271187164577467363060808411542402492965564609143672944670904786570301417257334805283179650285024871729193496152341106402242989351128113184789279620786529209004560573596753468835410483072631398326465039880250626389974743769005311327962816421961395787527033459855762516820274004906922093676139830471963095319195801672878334812072687872164744852065288199955484568462774862423566467547650877949575682515430197323983389224526939684663674373268216382059060632453575574193427972791167773865766717018752338133962528817531809869848582921624507309313303660347704992133684462805014673336884236363059021012630778935219490528375641073876092494618438189612933831456399351908652007729805778759073774121940456614950746100087309347873071136013864219377065730630603877495864560304217729985458886512703917517715147897293421310242004015218540279267176345270305448394408196272503077967068942739827278384900850378378491264291299244095322402992910468080287065117717444428691168833442593759105939929644904177361816271362922054445361597435114696754971416826337747798207378619041439479527867693991237461345797)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [281811021314183953288591506789509633043,15227865897735188,2480568399887628464578686107970244795578853062087706,121467801659600868389,1101603211138358544085906510539694078770943320072393771,2463393525073518360087811003473439784868836232238128,15474204284392618,15421421283808427,125106912478857532594,15623744308810933,125940452402005906615,148459787448,123125328636371276985,721436678945659073170893001800667029246266930610050255,69235813989854400959545846601076,567185007398778506051506683612304757,68470899112834639703739707937820823434247753891407221239494689152120079274691205470774369010947354960758343674574911149435,11403541431075779227817943433327617860104831433816809866828358590003008049919520482431078542732512674556109812443774422296846838851016186,8533600328871494314978448895]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3560793523388435409194840715554194117578451418468874241476951765402990504606056742552899272079880959871845209635423382834678608718905720582764103199017564767763780433833126567975321868567638566364055830002279054493665216248480770209233297870764083506253378250829265520773150815288082435467554360695528017737899638636187772603777513543857271785076859089765391555783852539448440246645365961665192516536364427185714831803065844145256940523600542616676989985822742045221599144698155726254860749347979581862805264454073312276911918769617411670693602921016615234591736294555731211100437468163403126463742937108818966133904713336748725414743466986450907915808445530461866013832436004181550218490712765197595260180615175220786388358033133079285210735469984351789596857433933761654590385164499929655409211411758968780970748586732398181257441114643406087921805867717929439771828155263617273326361592198149373406603943930050625800256666145398263218380051967151857645014808182132903130436698801408299619913214678670481219261540018974909779304930457788691243264953167813264305167063541953833139049250616257167623456867750556939511308816514037300195179779442010460607264579856329230355211673922295867371885110142792500960595746841710989165328669950040313269087531998716290687317128861548224260439101953826877633926205246593026149914916990759043516576167636253191036624678979713141120257352202963071588237175263374448574904289978439584467866541087645644589151044005570641175983102290613290114304695623042504009083474623513145030374045246892278604752249454556441142629357932865795779676962874741923317139027772175371070706897301031262054370630857294669677132346073498794477595773815032611470534378670710443153897534430819320578782557571479066037554356791851024609131399678534598924656904058350630184868774102028009854192090589451066913277858982283115222176033981717718658468862730219216035142990847201813568992077362583300288269770268352450357673678706210617527601594586268369188157361774559354914438893125778590515839660610980265649460389813848341012844491631049311812336965137170562998401477889513903876085882553378413480990917397382344774794741732283724479947978891705010013529641409438156304261914386836824967186779045753458142041177751497175446506173519254284245647639360228319125939065251807126456242378097900936114346899984773944188145302810788940666957906523606801438859092237727309700603933349200689791856280640955411475833076276805611230927137889709845438199062785159330084672039662356369073119939323980647426409357773123726218971825778560521990391537856416223196860148797893524270439262928057218752478083153611341185698681589954622647383656052161723330040914257004301831302447572047874961677050806552751398429488649587380106304088092198009110200356498971460406402557733018005409554200174593413759816)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [38682367038498999303421315741032926048949767,126764729727234610696,38682501290526603175637321275183071092643354,4721985020816235739213540194724495857195,1031664230066418248324660,1544543071196068588884867125147094755274978732817126968,777065233178085046271644324599695083364378630752971100546504897764742403650,427196129710560897276319486232565644449640225483650316838276926098126110634360099313227,88066000847858773580431274631656733483131696584268,91516830839202091212988248710706258092085186523718672355237087473309282,3268289863133344097525284804195,1038456234800433927296612,730416145139295392617681729139864373028979547398477413,70581075013579181215741166589544,70581075010332554258768285505129,57003381317803621266705598980817587093056845649569,57004139461467950948881932758473788029012697028260,1051739546661867618932392,567179788214572678761046820105852592,147386046129,3693336544184604353,2463393525073518360087811003473439784868836232238836,4615343940339763719919879952117,1024875792218496114366204,1392033866098117581520745048013625227063578055885841048196821116943726568593691465140512517352623028997433034878077356341197573035827,3533396426575448058834717314754006865820915053657060536995283864114898896241017835456042843,1916619174338915858695950676574872521414493,225985959985051634747715398348646782815,3307929333751311697785712351073,1051739511868956834994019,125106912478857533286,11314634568487663138696731576904740215503962851907595516339348936553,316886800124171880107262979410813954474671970156,21332293111556207734601726883917981499227096578043287405,125143235944992741230,123485708967148459887,15025548778313584,19617044526299466521856696661129902982495771653351702796147,8369202638936009544286705564,126332331384838100893,995358191357626127554462,15570967213479840,576414167304315092601760240004044712,1890549569089414352178463825381681000040198624479075413587890391535909853789008947238602266726713626035315243962269732508440713854185554865286354420765240400479625756912572789643247463881086975]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 454878411780491217283259023239388664772157070078370068849625994292734679503385545854167121271458138884430449081735208034128054837509274859451781857156449230593197564009416856001555987647363811462564562190486556778626877143796243504030148414500177969714995440661134032450531786272658545280192682599577203129175962160164790865466823018129932851792934816888517563974177118468705435563651974509503853202198841863370906842726108368760058628311626549864451106839059305362126208448093196967908529993103606150161795459371744161670502731107192279649679349188318118272162971411907276981277536025868211227051414562528457945185507712087810309751664906842380646151736707041450522619647234474456249673916268544451556168609779784528956879610240689876160190012624302258923854233546932848647803149454118144234389441458532142118467054776608828049173661783688094184874352566452550390607933644517624224213656677879332148853857628717911629623178665186316521068330357025389572220671813697856899544551873069549840588114411993017589851056802840434591842897401242241220375712603512038918297841983038972879734397223619354245786354532774000978255405422174759116174593314236681267796729562813680639412664544553708828938008280217126797540569378691129861050743098280167925657699803978672325711311543211738846199582754183676933013634714586914198195235317089290412901411659916829442653865615533237630400168263278702898833782099782020563303844782802261172287471925897750004933393005000515002896204886094062018751481684527113831556412503775358978146037975338542393218462713005163910407910697532867079057358709095644809908675469048436124402768047680178071672776686602999976832089049078498526549029744134072154131709205297443168831108378175047832612303709100486165560184550561227889668166205135674326289029081671790473136761259887305532384561776955269269200512721273733343901914951189378589828050157929242632151535338608433348543727192024192973178740429082236217011113830059156153220930852108467539380756773839373226980026815146553438200092008672659608887493462281085343809163889806510078638258453854937950899266102892459368413060362337475801411148777781724712189594513928892438917483149492852961248881473602309741934207114063803647231839825140328540315280964129822366871801430071992881192647775814935259845802655891316020944911019117792663659009461134377235294890886764852119813498032156857037289158017959568548284745894851941753998343558475829842532119415803798636154911189116276693456508318186172750621360280005029048359797516039380161403298389945440941426123636660255471782295415568260571282916257633715053765745829845779427439412740500552681759308103760000117570560702943046641467786687056924351457897210108002831928006982599054406918662602243427941955299415241585236428013359447004036087818051788844657493428355349101503858170429229287232828047818875347320594592169126798192093946494210651915290040)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [37078542594655460998596040481577124,2103130919560393635266055643097982508784583361950048252957082779752626,605596502297242189357317028605015629276446157556368845323374172348,229579516026061895519168188801417394868982202234223313043908351033483956899155536776827984049019093,8536047980341835442569943256,69927305056879083593766737877210,256729848579200497320185509484907028612702603546408002079560931556,19106137018835840957254668455414944393764822879577337791049178002879519090,199394179373058743697148950166381140341,308408148236545796974777080835061438714495459146333603646801781063297597346922935830818450586734189168740821645601197212772493207074347493,1916619174501234588079859044081334634944998,20696920476498191711503808867004866039078836443272575108493882948618991664803275942137649330133030941335840292461363513065502152303080950720469500,8451393362706093923329972735]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 560762630785044539720842425017938162523976334935978839435575848355242013976708056266415957108876119797140498883317176839156203112227620374919079777951692645629115945586177316090047925277870462818716130645078419168730439030160096045685638763526625775052086379279640033717231463915020727285822175211753288263170387249148203156199384505678629690588697773952043496383296018087592600422422149490581338784634521066113600655149101311652490947218650374040007067425021043703456576244586683031830802656441517263189828052225839967337767685075576221279483869362625949646735796256214159544828950742786843595359887436977578490784777608104417852403989077646907088001806958358706453676523407238334190898749713094524474705729374096216155303605326390799807850082157295665609502724007448729285855050941913834928237524945620730336531199401963493720188766613693085480079891768950631305750044828274999110460589361226766072893545601389081858673948320243182872061608594427001850637836219423800300402976744565561413565407025888740039800104422959693018925947426050155254272451908120937526157956628450186073089133467415650742974018096566433940020203326390348516601884824468285406136588680620181022599563490818779982725026734028248306616493324046873685854853045019292479818973657279777881711402926514720272991731380467519141211572684160647633854417746702815330516291189732509882559148289291936761195091276540376688975972202451108237551388277290670251152664000007491916729852009258263505139452309293304080161569351704473137656586215077197181268167912359126143006809765242738547806669887161180204285235146536201661162849364932815696576880833838929949889731910666187794021841885236076056785273575567882492405506950178425578437578303825667943390324320598948314010620543993052137704773658464884370901812621348764788505531216567865376659291708619319917884706020741454374489873664944192875433945027560611840474491982579170308842256831440051092216355640670194478973089273002848963806670005660070473131154566767466485517723560460702025896218400142755265965531890565701732293174484860293196225412606458277339030537071756961206490978829582192919342232308076013943504836630701802633801291672696794136483567270737725682061317790318769927811702752249351904652644580627499652260910202749188589181557303720358495738862003308835096392990875375978183498211355878405024429987458294168121852820795840205198022177758958414970826919632554842617105210937855365953727114428921063147444159504551410729971847213740057090747321766019937836151308956567638382836658830428232842736781762228075813259114552918513120880843276852580629272964230871587469371293921085018640383358606575781120134578536809054242935341951167037290642306180583328495812384814627052509961907889883359382753183978087537296)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37647479032781469343724545737140699273511629950503584238492990968701509447775369611420525865425799759750707667437607258285781213616684,2479739168477214159748123589681433218511705661872686,2463393792682460742455288701902059056649174304004660,300614911058226606907760335218533840786827614775,148458740280,1393964740100260887103775631151765384993343,69927305056287634861903425378892,20317807121059645022474330645498721615933634969788848729,14928779943713401,122296565148254542458,1876591483515,84776730019711454914702035512877163176652828842697,235654551039216756393726777185044086562482717586774337724384094917523356704717046952342114073746151,166443457976788492501974657761046312736024319892292731247345,572681748346290966598018158214355707,69451935860136988395560926026495,127161046494980152065,52651892224829661913255647606982904977401431374928525060351162248850923223284718347,1051739115552189626391452,2332292116557109542736016856623305460314641548951959387745980386483102,8615850366254026133736364959,11403541431076688421868343971960680988748101189297714069265805005532441052658520251062339165080435478896553418136538452014379285547686818,15901995828342100286108164663900110090323819128385481534241489995141420201383225289815230965139271072425034085370555308171247943603912291124685164894754031418348774163113594150830997466170196597722,11602929709981332472601579921079021801300151816397559928924456006125494624550513671303373938126739780976123102330267275105700418044741034091316996541736131576,6447127217658490774004771747149300754614044180139729029872280771934341460663295]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 645737553908792842376593001515344492214209870581925113065556310751110935981233770383828995460614747655860454128264585382239003385369209104922248344050107314237792913595007687935685252991492113208071028211333528785359297117041373138196226028098736100265399708797843418802881804466026029549376692081509317770593161413822168854335821038047630380779040274700851685770166238730957031713278070110505251181423525793394651006772250101175422401371762839153580501484544194899307066555073272507109857392030583467240546668030994580480642936885722273171093385486942629462215724281925388860207735408701903944238343356152095439339026356365858183530083169332227867991986519892814110596824759613277809127111284432016232097128866944404877160501875351959623376042079107164155135686596052220970084631151998877269392470878210757260306972836919425037780283491407247367708945828606717291480877649511883805252550473201038781968963906290908497944164781556601545987392269938387977197549068987024140318526332860267792712780349419860150256190586868427504307903363117407526226592144761040399960844624979722825885441183977120083770742258860198579864262097246162863212781337847198472740662446990591539318462502890429810068329172736891091678665047074764069255282402029950873878728947615404700915222452643811336987182719442995284031066789868781403801545273261637743970495498565396773456271665980107922825455286152478079220653213619297440171204694579484612767195477172459979343906664828266110188839648869522939256834514433225411075454729838805046283499450294504803873291772570990720890121745265118104428966765158307728309869455823867007350360271827014907592496428537175695936997775020854095264174006328293070217502133152252357661490119751176618039789509753150563963915789953892994879372560065143003890064880504879069957395871806352324960501826615716768315904864705017823255743779018351419600902551183008808711680888145678589568870933449659597825782240371491163241948260924792019957783507173503863778268823283517677082665133960311555251843658102201669005632666589532678344348151855896646865695389827907614229731055134254452259795743696753340398427285084530265015190182288788803059462124622712742446847634833075634669135570301338759092087949489030176916643517919528919743307138439955074569352487460623689354774403973705611286448164472196507734762118563747998019533528940826416928977836954109283668368684866296076489227118131595967207783757411557087995962075913657181992892656130809687272774790760355788442730098266102702701569224730337022854038805058624407091241368977347974976928930051247275842481496407600515637078046567870147211250315239853034337329993355421580913821220789087063249459872175718118019134699927930173799834128823896270199725465810129684234824169615225596205126005161395365480259126030595371262040168)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [40323728131240761338138923950677145,3533396305159109083242928761126690118711335198086366353443410316798235550427202007836400821,8398524109233535368553405622,8345329897430965788102204599,295711850491730112106702615741309654477981195448,126372767029025152185,8371927150906203168004218042,297674348736308031353250251433265023740255771835,299636857869921692069828717953207830819113114812,169926009045180368837944845908748251687341050746780828219223116181330390584901783753379343792568344329805003669559991970098683261,305740289611161949215212099532488088959,38682441475266792854423040603865357403102643,4692738435204877347167925724912043531705,1051738754028333201694147,128386126751916301766,70580990671228353688033663229384,578199019349436439635096395136179665,4692738435204877347167925724912848838098,322754916170389041005169517861314140889377806593563180936040682810367852927952487203211756122278532710491410492350575775345626027880455679]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 33985582409542742182281962413113381957960096334593192342350684491348411361244064064042480295357284862547878758190490387716488559979758465179971492717620734828826949435708665310712549286092776503777243794846092125711745686219975713005820040180370281878932939765656632240954481900233178718162793100379161050552365569778315198424562463441418467925157175321554270807109660366572588886362650066820824175048363728621227406822305573728443462411281067148561822157004075063373339936761378615421142369762585563064974116227808923461099660038994081424077129693180068905362195473375452365911744612455266456277767541469280330255345254761059746897811903788095590624488971741114210565069277743736499502870360242480644346057751552697927561781444353545341696320184180275015305193095444570994379759217991903640171543615792483226961021868152781187533360976179066787527488430898147916570671724644173723617718642792493505128248180231884084935287499471618996304272718425931181262720724788494571533342290364660749885374115916583484490842940039648670253084951110788127286895793409209382573441636263541511959926245987362161438147658505691889987355076132397484660724471806124776080436054535279438860458322073819843040891316006683102517375987757288982598894709838738481475566802742950303759428040334214120372027247175080016649943255327248318768750383701354646519201527249420037638646645595206014337018015021935982892694046099577143074734232947210756423356945171273780994487091012440723404792683659435279351533389077941285716971647510378812356348058366899215206286456933125889716418390592147646798134094024581584735053238166961328234515997924349680184049710140316060743780719064225938348599702453238157355779680140130562033093398657013002737601044076331396210287974929189272349283616816785199776835598822808386589112069363517134603742518751844635135288759172197424833921032132797800254342576663968815203370738187393124683097527419659696019517845960566806122648777392208466706861864198136634029755758646256866912476641372813059874547647295869617831582653658334241891725371659210641088865303464012834201802349120039864039600325293579843330662476760587366959204747321384763771373306303024023978898899480908814845771439189227527491525950924232387666740833213263891220395245701361832520014603394130203039199478845428121613889594368321246070461448648943755882300107611022595031452467405271710355485089600576282866578793977189419331490344828011008634518419242493447840510520217702179246586699634885450837084479422841480884538934453954768121160381511041777433445646350768831842933197113540784717098841840575965236670578127146237122395651343029494316436403347101982363765411251629908738522174501784473463761756675555111374757455521059116231489672500540465024805337886640796192563371345400109204956)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8775354693970262652502347119546410781604748392438553199481300623596711180776666124668854373665694089580017484909354507,317867782465085173397868791913897940439136017940,8451413137669663191098039829,28115568451251410934749146600833514696835972024677180244345813838208805699496391966906648895068,45110495644783211040979675639324272,97862204099863243353517371450928357880437621421488276521469427122334144047500385214267707430234144154501080296767391196104572944288012933650839476679806600519388,2394612348603799199958092003101398622091640881579040481,15527370857258723,2554350682866120707906098876110803011554641745911536,11352499458724360814285584859120875645201453716563077689091180797688,121503834854666346234,126764681347112181499,123918058929422540541,4512127639276525464116153458089622773508,69233814506534471240789254840079,51807031755128557582568527829685640340822714910607373624082725416759352684862250803,567163407788337223271637043863461688,8451413137669733559842217785,10784391735914210886107766093962262452874829733351461673257135947292474,712453924105757037405439071507693959432503383175896901,2603972876948478525307845899362831593364893601701723,3499590693590362965424065058957446550674478066231085327998669803766314730089078973403078509,63613282305565675720695827869376367,3367337155829698736964179206000,68800059097207241285037682958194,307796251954985817969180018647464826515846143865,4736606528769869814110629977566932475777,3544338873361326769156723882164904591578504148641683371878773412313114669485972649156026267,88066000728069408861265608118170708138271052144555,316887169385084906119849029303619260032683712434,177985335403959858443171390715635501523525510950400709389344177589944684469141875699325386704960263242901493107058250717033144729263166366531736150008,4676787374598263888449254943709455327231]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1257993780179223761055913870605209906571966169353563883544532311180397301170999372313638368123251914283081047425036658213250560971256873561514167585336249168923318781872305557723296866327266747836473507481379621733041637990008850878909687937448503945782562247123413115939594649763705759917217991987062114702434563480853052459266048282778522678505359807104824798476895063240381878284317506516548986241964712332707175112100800486725995616958960036552206694449845850525413153651786630113797889578848447689635089625836518875306471860831179324867018771620015603219033234036502357377244805564228855110814910451277823620966723368195632285528264182965201135893986727140420943407873398467487596153795841597895987165857317253747514989467135262414810727686749613845156920288714658922575085305254458121175809996677405981914016126149024275595202568666417027628114886440835396536685523700130978299931965529608770618082406305641363295828572720216205529846086656096944249694929606104703181220851167657799406103244543913522698006714174058358200587057106505104987063697672361670028140316942546692857182014140179125111268699634133013378056009256387107505868158262244889371544420938274707696344982136064645426752499794256075468053869499763998101452718824389272184002429044978073192264612133271658580166078962171177846898554071794501716001172191452681729387175183159707184770716245545260028301291142868285954941884037553899708948191463853634723532127008708036618542072012453447253670896835133416126104682415712632764902597536197975206482962348699607113885056210168467886293243466415486238780390043654132986860471662277437115252432135705278457238793720018451391183044069017293948852392623904603716810585257381237782497949675481668168190622242142230500271276889182484382544466773320340526850084792079291338553746200207017643255826784696699251572683537396881519765709463513177845271836700895095799582060049978139308845508505909724553494775354526421121732020896211647651684420336197254352025910048306375453013551975176435476844827761538934737478224537643715735641714730257900976720823743476303086573313212666203518823692422679756242087566517984041546186225515617384963798891397681333719678008752184186154154566724575937014029674254410869602598554270402567393435829953679287524609906625014167631720605277037347791214884216863410195370926121810068370892181304030895852137842096646082351352737425419523455291438459195390038061914228137691037506128867853208968134219755566000388071565027804589608539236218162322902522565849849801762646338493858142512315725448503013086270071348642779091398742926450493974306482450652581539652995894879842916912080736292667980039738346686898745027899707126430949409331513380758776573888274632278239566491514213783799263039932693934671241089253732558352815125495258957812036872712692595748621566890946386468206593652902432841024371502943717491193020533)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2652188172995446002382953522909800540684180063932055138479820953185199408745082478771114949528515597191329546249384535245580965196830483783696,1388742234563131763168948114082278110069326556254080250609453303517153923201161637768102185601051124595660779589109348183902105124120242033539034885759264,291116347530664348959679488703600468260,493179123099720714909636585363821240613,1013375979091853678725069819885953563484268136339580088746511452432493072030638940892150857504045573808587171537197,409298423879878017949918924093384153517372640448751495765339784628519761520337329692979,1013375979091853678725045372470116005983866899958626987773889089311534450370383864483857386156078409416174729273652,93196913750353308908585148192730404267972600958581596794017434524323670339933081949404338775108502420586026800851773289353071600451654228226101808963643924128150,125368663940543612701263813358619532747956000859977792092094693875129536846949860777962354784848553036514173340,15353066369257551914954384977131214977072084815985161569147534416447327960065042272436912212561545480216996,8664566880988743303385960775469131929580876455192646850434919035396913317004655005164110601969825741253269203999367625,177985335275571066133685302740642131326563985913700383576935608923837034584332633473668160949217780405443051831463235372026990400932086920379367531007]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1055068995245893909205329547547245858037566863398601558794713066595740914190991583630296489175956404002700891567253258778698258981339774198917333507558704390162629215938522568505203031891866304732074617901388533921070260770710830703236010011329344187169160095126132145602068924179769564315818067039456620291201859119195665455211296421698292913926171188627975164658752959601403055914674198318043344308319486340585290203811991112282925804688941801274913302688249781387805732085760872552455738607332655658532782441769769677986890291486086015564089383558061554792541166581439866268445181342673953912218333314539874586674566095087921273589033409977015551402246320428955247151250320889620304992904046891712329432469289905700660330611365691945505979505207723998607535419273818904798254057539812058131235419625303311751662452621745581400248480281830213924951136898751898378436229585142759547443744273249589398944394325287792797311686748222310077118926772454222853379252500841979066473818093279980044476660889679750029880611186869026330070473619386668658769442473131958394392105624419050812257656097969972523163236166502526307005613129305745916910004547762727066787613545645948083724827020390149437778100170277855870783148068226955054899739950246653645383197501059592026491624528515064421488642061038637435467414471164069888366534224693566680594991259936697753532310163300884930980179669758032275128842153241415111173461672622563722080461600410447638359643745392699486967368080692989779842212198145454589694860594314343929134378342031029359447671852756205466431612004158661384826193033671891995992066993339123396662591249422283829568412816305488912256273154617371175901343920590613738105990970453367534964436773313793783221231999883146576641722550191071760286567134416254085699645364074410573221472043640161125911268615285216927861103272411548349744400281347681650425726977292200157413251126706090028821269864138306999593865636930917846336731493341931446601337198824626057902508366866693821633707300338749435191597048839002600438339342537352150914572443331400699399720575412553445341226031730649953327789063911403400589589051255946270463893708861594360389040161283670069350001767817922161851785870023741297233995488535486481163666660643512189712512349483931533065447529602168823238226206514658443345745465778203909433226366161118686284572978438200883416675019775461609553092971498494884656605249504667514235526560932691689937128285027862620855798319391561085634140271927601465723135419185220102178023907693036514621279159775210391626623095806473137335759858082861099554339886216995600884137532696083741100574862794006637157565301137295274342407920742199779212748372051096318768778976696160600904038574954287521445639029767262714332664)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20742921026022994242913189197845245567302374358737894069729384299478513184348257567205555151831477358608545414653670687089662,8301576020720465336115571691275190321019837644461072283843699517893408939466013523199226984969597952983676037680440319]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 31607559746725655368782889788618488905577504854910180521518048423299282616038368835418226733545674928199739339187619072282410653602862158365818843397489002163282201977000687780967358515018237068855944820120971502010791032462855134038668441304138364773736329154528634138646747929312048532043394703052789286978414283437993380511751315209230538152103375320781475603335089945366718471768203655949750045340565445113127344145578325045745097915038298976689542213391527422372918288942016128165562505250801808556361074760673988323204166486268828887063598453583671935365787143425705045501739078297841061621560459783435082447675741252633090619169603741669620352666498255733691185360263504237214837043527291917477587445223428379456971089233635295507278986628723900678919304698647567303998700968221247675843203547533701742859014440736209052469081369266547801141440947744621933323122525146406432803116431321777231576470937493369064037769740991916833832264041054426406067768929658851414761175198605183043328990068641376708392248350054274364841504303726166951171630160607220942195323813596071840188669464789875127564169152507935213585048376524794591977052189116336540864158517569038234352689776645635321324053995104155114896049809404302293300536880340864312169489868885100004131006218478377660311029056943811886544427665113298411443319518625623259541407008301677968594926993573743321548136537223969736774790784879228029225148194534204922606538472281341618324660278843460794089773019001839614115570463813005394837822330044778718767110270618504803244478443079081120540443439188528427111932879667023373778506204195495137388588505903912137259125606316377021466056866210547241587634445332693158473353132719217145123478895193198877595513312667741561220920809442802255247281255001032954019864096495409113623592138739750496152306805770588259154020045744170294781749480479213791929725661345053470176002411517608282412518197294227921621591911379213533991466807017760937792478129588205795393748372770222634244617051338514494194346584417875879193693796603401636562614236280624070628092653335993168817356453924575176258390788247150082343427967069471360115163455092722864089090622440472914612726861795144380086090569720198841098455697029201657190554885123047266292246625017745458282896897195756791044885507783313626068749819284371911040389695651630121515795430539257719146556048993510647836849040780076354619993874507777865057682131455763188318198856112418743300086673615152545245102449546199586680070991087385066567640925688383602458324634585970551644150358822604225797512552225167111930271242133400582564870576424801298919488882480474523181631044862273645590542818774361850998210720954291730695627708263684991372986570142873980308454436580597507714026796354552)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [69235813985132034476676201391187,15527371394196577,20402611298,38803182554979087533322865093446726137849119,6964473950859601505608801407521836975042531558625231906230,21332450955918942618484682015956142662586539009877878203,20693871893929523750340350296151212752593750532606581793666543404323830979401666801554410226189671549653255624586851511887303636560865791637038561,60202529675258876331742744817640930,212692056859963508242591602950808806883,95142960120978836765649436660936256436888812306989030786338509570549235,796512780724713333279852115742677971464720428301055811208424121749911423521212555554251439214134218436345931922531429837182943141092936270474747495647665830745974271]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 358658800801893234352343955837300097617050493140661016193673117860209560632650525879804906627247237834968699702062411147628494684835684596354826109283503438181709299927070704237543112433788360195853224709601106363138107467320909820652311676493126162143803142890457821043199429419586969327496207089200597671453220163276103967570407658075568892189574133844662834186702484078884483913530619141997233196214053588638841349829954474234079446710326283879815525186143115297237305949708211475039389784506726229620743482212994632743294846589847059901405757896055191135872386890531094484696889685334820849878162122971761418750289133035385572551946914102946290578438802020763443567461733828153684978780127018303131819332777316361249873195386478531738762034976511597175008710316532894468164539888903805317248773091000280313785911953871057996327072475077644916078358093532899682121284304044702233294627867537772508376765048749681311031118644841732328650375127721415732751962574610830695749949096124048554971988350791379267935255344076154291786595707437831273001189278193747917407070795927543905954761977318289489945050328531132104958600589783171748816185293194564520950796394558049771938007418674500950645139898249195614213308685598705070276302148702782319533619630815191003331702713834669322593321012190834475644334865385539759428996039025958897640684438127963068393139949859140875267078486658667163886514097905261648622557094030571976455003730834307820053731927021629568657268667785632022913643453020519823604830300208183670626689808762173094980198648329409551460888444314126742768379624616529959625100583526333943139603236000548659016804496667932948804904947257236226355949274937597432737838993999878734795813220627307940978732984815623748561662554446614081545212570659366317627823373859423963791536997282832747678381127423400549771971345866263735237168066299049581606840659392234013637759450847363731636189201278791613267022675427652439557300649439030027799211905749486275041448866773168948874147263916386009628963804031453981405050374999881557419811527169058098246104551922323900273015638373019273248527697174540735043939262332669236265094019338718695639957626272281015578125891867543151022167706251833668070865527658447156993699123672349624706918007550503508084193039768599409040406575491800578585586939878592127845008521256977184244275850760184050557282279781356902535366546635343229644425205138522692180709113033670628956822880408604836587264361856925073534427960981684243016054457656277429214648606284031714887088396884402781740656246909429669171609947618594284571553885938881467240935029248216499254573387809147144065040938575841368618602163811747718832769726334744729157238746923257189350386001169566550567500836705086230886591051591393242252633)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [308362720816277321433132146241533946284558631965616074110069027607498034522985354081749264520458854524498936661870741897953725470719715023,1870148249296,1354812982230425094793585470228615527466420134202170358612534999,20188286635732670798748231908419332961959598295446628061,15122317612918494,69235813985132070505473220355808,21729774074305486155786558594260659338465989197426931697037475536803894074002738558000831118261388336586705281121074012507226622494086268171954015,69907439983678096490954147080040,15619808206353484246932478424740109447490187500270127556465,337363188111555351391392665402366179072097287694533901139423897473,127423638700470716791962400587952304379695611112026631271959413053891618369717319116725551273343263127027951506,38511432207209783525895844827801634794864092908572304246325861842738735228011613410161307628984950730361629895438817549461660387878815,38802250111438870547545233278157514721044385,1984604293818195806954911866065450552957897046456976469385015003021080070059808237441205531931254073134325512430182868154468562080467558934204863637440877178889665491887406985306633924996343807]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8334714765803405442205279344162219800164868824709351319675780290379563045653187321092839174424524092442709209120933224186969042241848208578294382625038335396674924938021966224785234338702365096125397361982487049265142032475478299237462895952451360169789394219594863370358614653496803213400979732182912588885620008890354979023261014991484872966759573618439454135153482689906962789275962939380511423904068526195712690337784159276026266747740998685781615941346549229155586223112429371030920683751162124070572503965909702084863283270881187362137487612320329643411547940734109109210711531339846774683615705157900385646072774592262350846354694948452230910905931088005339603558476579232183512377116996056047588687733886738472882147346279197092628868960245032374962120501287069282876465310511908721953799259174866705437769229571474469690033899312314315967766387908647117315135544944130891680173755411302007256255687238582019417147382892375153448939257706391628657965943712337410035074304345180529403090331334044080507326500529804996757365446595621750377059032099211228114556353913107151403609921096586836773088008610965010856764739200600461374921270770909856611811344014128157915365185171764341872430958214890374995120808656269545892140175796788220429915337989550174961501367017447172120978051657674395870675931421799287256254728472175191178057428472597732240218488814518911067169651101359101860677704781553515267328116195917810398421697752000096567916351426976902461545898615870687345374755241265445602964008229016347400880670060509660685670694951757002409936907875075031574142481025911799711736377651571937372894270902151413693011872571847277049386161665377219109664037011462908438431426709202324044722562622682860770229257690130958272369917796567005199688340725110527793806502473804747462268196287452668521749783390424285799709916395608758076592591375176688029567882587944989743023996750050191611674864818935112037407433476249382144007769074388974460561693941506388127506288579485714008654965901573783910109197630436099168233555046774172939851956480741641194502553386525436223213287776947767630410950262446896308046708474562613440643240529785829140993597564217110300048322243212872065498063496152896699318958330764460519096757566544623905407496234057881606814220198330044398128680150613208714980266938039586593747372285937180482045548076546479241041693742312624962138111614110209973506917448632936343790686999531945369986191077354705405034400958757716001365335495557932084092040846954362174217647799479268074013986327970162015228034792725098470320642197865382722316320554803450611248298712454059767028619693301737265186108366846466901009971905722141602281082485378828527442685716511198312419820438761514659245098009535224631210092113475659500688510636)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [169524198555070658562788149626070729943546291285440309423281057288495297259782655388564974001355230778532570754638736583695234524531958995904320612595,70581075010332608579074835458450,169524198555070658562788149626070738563186085275095544605402423182625849436678296350164651371583346732800469328020691697306699955621600191939526896069,11377895153381774368516620949125194817340928547098252095832319503129106923158411339770290614138063896788502911480487304694214255280991383731082489105465059839]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 730705388888546267037257131786655690168556385593686296321273851274050094998810712080239289277909340756415780440680037018224731615445756292032244959615782922730157107458865763347357671254973788886965162748720468500170858053173791156038865649611880658083892591061968217970753541287564425373352549980801630769338110572556696543155200682293691351195610913531423189105383667993131108115428885765521132797779117616390977403170063429426889987859082933200812350428390425561496851457390217153382512021887277662615742169804245301494189867057582187446243252292543467178776651785530850870484651376325696581849699396859115905611451615778452420087439463963490767776124149391433478858410445172701607195130871023334747210938532041895444179836299603113964495423926628752983835982805644304374176867210844258545773351869494811944722272990322640021059477855858820794621098707767092591843955173318282914764248334055139520126515732940328244497741263953947467436281636942026789724512966013692866728464833389876964401001062375644978317850459248293377979192914464962712872545122468571547541257767400153811292915154171712700977829322902679571764173022491451232962909524282817257688953269781544630306065474021622093542723834357156128460560045051532655114866120660020427468545243826372475390049504026580659343449160229947273223744851678310064011397022627105215267938306803692524278795897146603762637199684991279671067632943079499423868369230216088622827177823367406613219077146825120099174146635875057997115400920058582446206091152361260598053966221583870001970628322192804241902082839015058628504433084644314513426021739170807554507613972926293591483560722110953476568422808334231624394630769726231384441756794866802769034222315688331054482178511432327191889325209037450057502679740699440599273319159721972569376152981622553423457827342343044507901332316931106653824402606547041276692735934911995410143324415562320317742852617854323328066355345861434764703823873027765340817735519556705647995568030150928758100017475821693000626823731913239701599795083709098189976424117589183067628161940356751261736594778293400396507317479363877143821677394323440312703310034456798063257602452690103524687848299251951782226660428701056833136276235186817627307226277446355960060727557209634090011923719613457286845145216828105288744125525164974389453793532022358992709083426782803322602647063998153560332231255281599072707666678486811576268213443196101335858151387021747679933843125557703407406711051491743111477804105882221687584337262190781595633884911825346390989315385491190610656976281886883130949228334470243534135988195205950972760568384638511565142592057711507937380351470163289456137031794778505966302329849903001014390440506661276592)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [560908521613377745658239556979721979887854413335812577684859186553065183799701625694583104329967539246569645314843268341672640,15623750214068931,271179793743935201531046476141237643979,145237977805,35536663516926800410117125085899470,120674974606304750288,69235813991036703948119510985429,4736615763168766612058005986942802569944,14730843690871513,69235818830280045900932190644958,4179563652427549416711757441773,76006292801014731719675900597689718104484476103410,46710270707,285804708894783799800961611401312807671,148457958136,115708832505,1038482426519775446149887,2504646386298111504377845128535401736284931,1798197324552,1785849228041,576495316749756603471949587488779037,1845984668474,1845986110268,1857798712128,6446390880517654341604047660258508740466267184768031511016586265793813884808021,1031694024579704590019421,2463394331079945937622824394713636270727788996176734,36843219267795362675362925625846748806228846,532374232387833465962916436630416239,8451637450077511537241467763,14836409692433268,8207659807779973084289296443001086775107267448,294727710330451792190243213064667229544119380860,64551381168808963453445864532865,2463369707877646329382295843326324596418747845159810,2480175371036963199212494874992960880269883542186889,128386078372599278475,2480175371036963199861531982309814333836195583339413,8156659550091542019687164830,302666579616491424236781621299617490045377817504,304629045193962119073236764507610545857904094114,305610277982697466491464336111607073764167232419,307572743560168161327919479319600129576693509029,15276268031683494,14735224557120425,9833197860365142662722582444608522269206364668666198797235,147385461684,305741993333568655955527711118777002933,3961699507091521129016755235768,4337971620718603565688125336505,274454940333379726998612928,123918058931033353156,4912455596463784758257938607045,303467979844908465599130570,165314110324380478365209578702401525725342689427210297781195,8451637449356935600889211852,4199311454362698736779508886477,2931588308253025844315112647631,34400759437766595860423767918652368,24015403004543931401038843736173521,212686946306767692283865410328463420371,3961659608259324778411347684308,4912437462133768681051288775637,4516285764802221305012859186134,3307908780684086572792722697175,2693854246634682870958395894744,288462110706147077643479683010251008985,4516266421989107470946063887322,4833217762395335503453114084315,3961659608259595000986596682716,4575694797429831507103957068765,4575714140242945341170752367582,4912455596463820795851050593247,3367337155829644687171580996576,10527187777519456040206032219439163946605882337,10125714474249002219938788087332641783094029282,296693083280465459524930187345306182384244337635,14735242274253796,1762224024549,1774036626406,1810548304871,1834173508584,1881960852457,1894310390762,44461240662433752828473741698608107,4736716620114328340358944851130610756588,578212002633638396551788109022768109,578212081861802091551879200240184302,146312965103,44217990394058842542234905365326833,64551321932919595932099828460532,7883151592712914041070693367,145237453816,43893650181148394655126076870437882,150606425083,147387100156,148458941437,148461038590,45110416416619516040888584421911551]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 506644416978600295238289800532854569478366841288638229777933290072765173385476572576928635188415295100246148724183064375909301666252032852670977829932788327929312485947878476995084300805169894625214652889876542883195450623682388049469068089325705086991047153165625898439441675562465140261235150842697347908864620938733462505700212914406661564167414372312403861664595863935387013903061575814343238836451483588479396178603886004933461652846873177335020400529051281887077540135961710720100106727038549966555892536527555336454819092937086631325278542265532146069866219473129434308437248599862191262531207865846807540245549515984525610876492168401167651130063400397789614900751027198659348269667132360537029107857491454459964316488838882314308734134147500820115891498661804765422718476299616272549994758226982010369283914099376085149360607377379463044445489718498414278835746888413427681229102571602692278788741001121412401538317277155298641765810165574677795331211451322585600173725813902147122598183890577956137893639843532359004730682166470256466185273985762842673154964364573746436042489874387938936126909624867441643094800262850838678522643543570022889662326406138000471978643704925431238478730139216768878548877295146042393217374813796986185429264091388899901313808689428565146379889410211875596404581138624891186720662645565198214155870973629290599998998609469588062934676694994183230466753642847443496221581740807633004007044049313688000942012294688677125597807670209602038967951640435640635521066220981335153670415165174662881212011665532240940480273693213271446751830254185315904252350851630194547214245814600591025777396996407600263097122809971246896646952907562202058613414979950035767898199514065994563540298533755012784346736207818704997146345184647500838351644733325168835075501789205494400441931581926412574213059445890490652975524625407262899631132812235279311259910706349442671610275637799282527896213392013522362165877395217316559953445974191318557248309619963856764365746238006789507770146650790019978634655427508461642026387629743769228502012551005634383636436466960396404112325691633808316842170132299289515224712992741534940622861640035698437921017332773439846745234654214846830036176291583748088633537434212094235762552261666898465761858871978164173783367750982401333407997750961314437976552691330808523489851675750908577640362218633153521913956039252198616039299901098710847440935892564649683593505515740870879693582833782653416499067963320900337860037629122363776510914541278488120581282698795160415023104444456461420133886764316812257110863953981368221450572985971317962041181426092805649278649250816868800721776419186978920066588449383944178572678507296029207014928083380789452768134805462310130699782246572016281471550881889306040456878989328082440567857918734415327336173285985888168403882958495028002293061860580943601997503017500052645652147631036187011106746734884942338844911963544495681311931381397512746701006831405455434642889634554753666541064825556583704359673652166809634677652850233548249425376733671115376181985509399057690201110539322860809557610378915419999565874240989606808017801366864615742968124693547560833025697395864972315305449512041887045234598326685367945298650369216342294418613146144953272998790306598880)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [45029366006368604359283886634183681,45029465118952888198867122942454787,125539552712201350149,126332283006326483974,69235813992955435547764557425673,8615846824533484254498008076,123125280256248851470,20581011483399175739931266244698719136854030712628685840,124710789224084614165,125539504332078918679,125539552713275223065,4601143073207005451210001295472451398684,127989761602974460962,118296880485785021476,119053577583770807334,119089610778836282408,120710959421247794217,120711007801370225711,2446561502417042607536781523248149003030445252783153,120674974607915559987,120711007802981035061,543652193074331871110774166021549111,165313915777686285099995465399445492079446826107541148249145,40080557174451331428278888808524858,25962128096456232452716146101070909,38620203875945421084130078857473087,362234994638955640049776236956856429634,212681753306747125441132805437084675141,1132582020774673485057561870645615002922055,78929162227644550053635273042151728061809953352776,7991961705168306560635382860,294816913309251991351516008241359582953084136528,9833179898875216803956658095132899612981051190829436906585,227086119329023653512808891021439961092497234771832812801164229852270489087076,2447661063330048512720323292452462393105861654457446,4331965722258202627208587964369940360305,34482156506288979746985347981257846,576495772311708179106422151288794231,1363652269184005186958997953219704622072777987831301340903091324,294727514325814522398394910464495108808570416259,1807661689774316348168214275873845123886214,38802234160703069720050854289918312078748830,1307903929532402378751325180844010723711468580614693039527339574030656410824845530891624230060,169678657646323812794374635271127745901203689663418622651570,8478009210553279853588753589,311810407884748741370513237499567616751556406455,567164715056655078543100153860992186,64551342483182735785312273935547,4601143073207005451210001302069521165500,8615847119681389467405233343,20179914781797626746705069673656632177791687903965981889,2528404925068882995107538522272663358113190548450498,8534839054684247048303488200,536331471165347983835383557687192778,1381168570341088734839689234670039929335929188693566493764463819,169727544831151222339133617601794169483873908005729135078606,4722649634814009722271933780220228709584,40242687687381390667784776989453522,32535322462355480378041288624581843,359576782283967649014792691971842223317,8424816769656296485252345046,8478009210553350222332931289,169678657637920178379721943491456558113085062300397010529502,6323361343667715399278693628744233108858603998419303927675280355075339707329761,93319692922339490690746725733816589650532125926653940449752285676940514,51297048954965043616548484597218018814554769774028756090015737159190205282859986152,4601143073197098299838614790882188078313,529029348126754341461529853155192042,4333299087964585534618404165182371769580,124710547331526503665,124710498953014881522,37692564055630341990399714064117582786505979,70581019603985004606715928292606,69909308986535806656890634546431,2504638410930206119524807686988434405174530,15239491553525693887189461408311844772042933596983542133146140770289331633636830719239,1041729107541934894624008,8507248038050211569595919629,8507248038050141200851741967,12357650346891415256920025178273761549689725829572124653330105261838625361423949883921374768978503571762731437816267483214728480535194897,6447142319150858909399628444955461354512942102736373526049217021961116865113378,37484279947431151083997409745251619,124710595710038125863,2504629105766209310339425597183171434556775,19721992341941900602135886924655322919983420502490328443,36997363477330665144080502691769728,5496763295006520285603437227411,300827955089699307344483615399050200603007495575,8369173125208409307160063393,68560266232999867395110442216867,174235018351640168622196128235375108102050610422832111300007,37692564055630629272278818170919189791944104,1309861528508219086112880831505665932816460311896257952099708330,38067225435891838160488710591369944214875564,4736716620045032713559460121333973003729,1392033866098117598760024599292475344131928017328526013653078004076055074520984817517243179383313760418280274710058482216475543318002,15239491553525693887189461408311844772042933640539685098719246496950551196633663647227,310361527308090240382160025992777224164039256181150032993893786097424159387297204294472230437748511813450725304239611355990906425229553151]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 476420485281364909795755237464998561574211425370558041050412183465549105459998698283665595111501077853034187452082243656294688176075305829755937756851989086431207139900123697423946495127102319479944435488293503932209089838201542896278835036256585702411992545393803514774427427039586202917635805474611657240848150136162068802987788321019579732555889795203057268129223244389215740797270080602044387852145927958957056159577951867133292136826658463340154372000213563252954692970676450102617756741950414941101681135052890615977760274242732306745982829738700513770101120896884256804744792307812522194666334730149851068393184364915598149943329217932423607329928013355115214059253827665080303960493486959688927440478984006416545649078016327432864570998576714782230337889724475717528903469316893330306498377546794587554617274755147573013331096582025029276672119425075424418536413950545246014305141255725000726743059929312784274193087198633909655982843619112558965417118366766053527430472428695555387786719882773422759507201617641870198245833359993477443360667037567083198727397764598201255137085427178245396942741703070853712981340186935962986238888092693522995799032458464025886960812383745602691790985860718784379023139523501235668095314158121929802671845232716909239892853795206233704987882459641532272767010279090880558431987793508235999445705903754956192639463068201432814889559719620929648564713966648614398068779674908870340988744971136563397830719313942693194849572928334190328197538028852234568930229359025256816710330527409569621955551002434960884423899143795680436495741649763726239214038821735707264549622254300408280200936566495306378141980290410918036636912927913752605521311437078875646798914492974557471334358105961970584851840467702077193681906936862664055711554115616029031293951206827699630355145003867206931757832858937472607127613808464018402847798845840222524969917454208247173043968937704467434267963837496498550516928531029308102892559515646608012130156490181285807063531279044720162836583580359885492363276369068812520305412797603628482941155672621542934999980318351282398448323665430524641354757558139478904165723085265868701780652177510775909276159054028620463586436616447728320673395249896332619157069943485020909976892732162192694136844285993243348163842453575426532315751115896565186282312432612654331238219085925629135504383405756945109311396714167053226842229932826010174040466650239141605772236112526662654939617933874877044264953628075761062418790610145102126541833195124916582390943160924653044387483811605977299262627338618653293668285340454966202891841741303781158014633731616874166322104788387429489474604150210300818786334666842378320579562067163742415253070124212947158944248397087752728158763451979997814034090930609370810944610858349041453233352563702958003423173838896003953548004643851257279299658105769006954020193911283895004589464704001650023114954790589965451758168920643560837684439988692697962596756200598170490850504999765665974402870532629186700464529654590277258512201791004629157510140649985682399131659013921488632936159741401006708033217274657991839513285450720157524227324919741791470447091302352218785212941184094439165868225365571353309222992610320)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [308768000409546273543840592496211931698878590583,4722649634814009722272059883208819388045,570911751599765191739505286534180497,11390232968363096303782969387253423131785397118979066801686761811608,70581019603985004606720223260315,1132582020774673485057561870663208531275420,570977825789833797331625842996752044,169746999704830523150423430233179348896964738618812230905569,2532094851809447570776728024226022233770286512022429075546314033765411801579544241346086743616493964954870244620588134205,11391492407305896442882943372425146301081780307319476722796480016198,196734912045438699784131112178092814151,3419608355902753320954110180363083818309878526101069771005330020018762192788077133179236169,20179921358554994735768201590278276609443705732603162445,36961721270170266057600294752513522866958169,7880733741073656191928872794,985574720703768204152118810611526589099867,4391781955624184819130839045767553986399,6099034820795414104888659861183667301855005213015890132754225517496345294909287,1048517509090578805075845,311810386090721330184174050541118525898697518987,4736713943064097238368702820807143468941,38313239084455918447399136768179058344865681,291119349386708020956235820473979613131,25962128087993308903481781278224332,291119349327285688964126331932235640781,560908521613377745658268675849088275512424586339424068547821927458869844626280875929553748022744983157121191437232823045566418,362234994718233369408034506071582584788,2967429076082324603288062675563905038331862,38312288716701624473066026141994070994071511,32453885830527166342785341260574680,8589250751613568313783791577,578199039156478248738738522048016346,578199039156478248756772711766798307,2529435344572749244123087487774339666451619359076331,123125231877737230316,1742331461711151782751520228520875091472365,27720473550906207704194314115171171504311966877053193551783231857786728441,2967430405310508553880243159746167185715197,4685670064870313244186323003462755964135491610365649831558733576737826106068391339041172812434116066529463540482080909416227516414,69909257002875334939249959350271]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7280946692376757608603498598160070531573267414694413520316498483577995067614712471144193387202244940061921559955946432001904501486219488543907339348252502492966942626843330500213342430525845304333769620533815483492250062961069690076907058520088649430728339092641772359430901302971942588098419857485842793163542481155674129717640972505463504264895220578354503596369667284756337021544580838353496923961614911602029819034067805615958448083002526884108839591509463556319415147326448908377892831760201677198661319366729796243743441731099249760249139532732733509274512086777440355491130588428112385793689068721195736011954886516822624933365539364293098598630178883961548239718143019370986799934706092762984006943523877544978559021945195778381405132266744818628196184716839361831960853774201448989203322471238021775933931892483413758016572547338603619974834362527112550437750670397779725681075373275442558263665082665422633671731056121057566655972600968441544259446801219694096062027731850287070312849325771227759700223658983908869769246629302991670897825879530025134404551705802121086370784364509156882813436320046854014612312537173368987911296661056366514041936404165106817527299419819107094337106436233069089545709982132010165529901986748146363845128068741458343292130293151732731791834329761380540522548605427959518759504637006819410427728419547350643213861749193181979120061599056878031342315787755420931439641581367747648356108762638845310113535123785367912741115349497779736931114340730791024195412787078614020359070386986826986582869168154126044861460375062757436057455812319902923915383848116765236564189221146726436143740301388896604952328216670673047695109615915469426637201529823182907246052805966870279116605399479309925047583713514671147829071782600274488506549003083370090179132439646097792955111244217420060681047280097653108603533702397805141554492978441220594183146311428794911529988103146876904228108491361955732031326522732372735413820128313170032962989979441246159180759425857368936206173631905565575764632386014848845967033742691473215001499739261455092506460965757319479089993429974671576249172764394216234672009334373365493653622838347595918707111377439035499878095136496043363178524167900195385204487538630924439569859401071435565499225730058004036912727520016537768878043120038501293504629494010189458431079605114609998497770670513125839784799727351874320606456242240872188045098412149648427910102810251645276388523237966129668842110805232763665777778964672683225641532186143902006024407403617228159118043762676784573090581088446924925308313193427733520014384906838435596587297393013190292714614666826457838152523895438020946716426895054210444153008985877185896468131939940788429701858644316354567537333813029766187037994426827540087031259618989592172521337474977387434793461439418544386146917464069846307343286706282168892103135473061150201215836872636688419176754856798150857280176437537026985355201722630445682643032589605733644163189950167644346428377541534035938605906177080320109808)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2571094207769118830086962038955964711238035465285643,298776765636378313060586967327879852830473072800,571981209090614409690713257258637190429550364779075778970839794779716141629489090972125667297610214178318344238651964297162915,69907498015659915682935819317416,69235817621356081910089396629676,70580937397474190655024633327794,70580937397621764607614309740730,80553924677041616943078183348073366783196692958853518541107388,20718692245277754254751758068334015818393981774836379861,571981209090614409690713257258637190429550364779084825559122254573527340358353638041432147832325482329475557953861337045119265,1132580026283603082657978900539700620308793,1843312390881850804104675593257076086382595434464543380396924939821836678347654183135611333222254883210,4824313250814785606928191561939781701323254403667530275648315930483205360531983056164933329445110810626784649186913266866816397723,24345929858770437458917662640244645538940145164259091733184584019292122608847006675392,1390408047256790813402182595393897697742058915540938984886743489,178010997630267769696284385411672585295997644556811276940364646013001396020353393477604852017765764986272661413691830589082554341229351966763353485806,2652570568969244893735155986507354144154997047242375052917562569280974988548217832849247568604628803630435575269942357069675286124461297873407]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 63402399212853655443670768401396646744080125241619729123118426636694385845894147486689515766891282968186041575936196795943300125308892886590252125386896031920460512363384922626545453364672950920794342806295805304975635621914328305492781642255046835090212277416799151953557142615384671133179815342936544522027832054149980104019873870593778214614865820344681763726363879059715016443385337104298405629113826013630789861671138860555238088530966242162917933676198535302241892583293911115040381303774617359130365381250469852252729580426014758160797516487969867911426113668460672985930291789635065396610110519354504071262004423826256745986367894901258383610929821163394783404497311068913217921460720311350436474730496914416587059669524616086934571824920894228553329916907616644485886626219276503781021076963372877112268503536508309981506800446524749947743639714999073216256125752909366774812946711332039281463414251177523030613406470602024853113729826739120968779645097836342790491006406830249944273433211321799996141602555068639374418544498171922838969423795348325773084025317449812979616429328764543175572120363420381468146496005451331733552929645302294864280962268426985549427337796237137638025885491687337384611956254433840203847103417732119922318857688497673529603928128508522618314851651707421930197658797028773254644612343075427280012423534232593971145222023804639298411155494554377547343920171864440752029203229249089286093894867222686596224315412331529765233808709375992110711385804600176654023830842155807958340476536718237091360800514054950685439098931360701550694979392553703925849654633483870524148119410549287426416081439014700476693710811867000813573845876100975631377233769441797427240902644639012575315871348261314496448645370977924698770751309581628431162372480443159344952510334351194786674278759131965364557643962401867205142519194738152700846787430308774116697539586765482111306109405122302006699827133575816238321857751370326695707423501737795943686903699861602412474613472919835388101463309990561373143319386603005905328648367783251864971068925029211213386086493610921126943249183859130385775659576584788040744842359716171749671031102504260872580403637287876970580461229544781057387185175016029856241772153545280142443144059507601541384035227835273024260459349672416046199040087577521053538459589333068440063126508995782193042389252113609040800601342399744379506784189256129345873268072273542162271914646063092150849837184342123068165534047597158344138384043667983120807464730270495927711637260052000488660894978866391586185391495071147073319367329917903309649891613597883460992363844988493576090475664909427629562566527781725092219276599402033551375845284828379003228915332668885283257775783888689780711915034924423993766281525754533428628294796036903495393162209367142278782587751484828350981440778818279146798182397906580)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2532096083573410018183857300348612588192279352919856186076728373402684024622961482346191698095835818482663630064477910000,8589247504806682855256208373,570911791224741243513593725497488377,4762839094443011704633335247083420730347806380095121780594141587105173203182505442173041865083909114372018829048307262742293754876,309096014802711740490232917010334415345611631353471584076520260518214996762462395591855623913341881418954982230701055]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 172903690308988979996467011733137338698499580451373351432886816245442113913652750474076745844071239894087615418614446602026173081614478194411827694195509372293900445375939193252985240568032889788987580705458867028296497834098344537429964178769196869364180824333908103768986491750647606242530076083937241507783028261100708642589330325372469152181846389710217739135230764111988823144523744802978266288319796267520907522129466038165362836972285361933194717473952644172158540481765025352558368995731527295617367190579830097232587863668624951614519675747580700783761371180189758185252034816456237183294790018543051441892185627705067421295028964818550502408855470715579974234349875192714131492021392193025718582297765898962530118151571602538333359521045824395141253767882625643490417279706827463297730197698238905588278595603405857189140495938512989455790321019624520436542425528245911065558543894959811637799065633632440612584638754691484418033611859480059541988935457005274655099402392837829066639001085737078352970258217486213230377847030614068316778588478945406011477651948159903465975201256118645423646044994299992640559681054324243097793281770848770499236834024253253097778931584132645530012669196374221240242426776048956705000693479186488870851320483459429242986964251453556242651998710441590578177055699437652092070608487799830788245826122385110874295380510619101859235040445022886783337793079272136806041297681700016742465600502605583638015953505598725250185281303749200799130567209382666896390040323049004514002293654312297190061982964206845572169794733315137567276302388059317867679487306681752479518184322715511893702729551317512317668566532669933019293557646902279435595288201986942556545104225254173836412580723586036215710190137667205291683652466758220517738067902377484062453666365671559898287037968240865581340828547562583143285505467530277561173869980615405127161851454736198091753921493131263867238787868024168887139653293141273864564051182361066101672361527951902708673081841319021317584981421697335133450547162962817146136053661008037998206878648115480074638579656333383532162024734053204416007757801922455498407309945683416659706264947150518222655945788784029681016364739975913701951333837638460125429590064649610433475579659854468286101950028746538997813773466054514449120783012290597947031758033293465848909299218947592839917964515688816471797789771446096126113834540335456532480371855841843564861518326360401110439555234832046667611248746995240923978912884761590104983519023593567220886356726820720573710104251842113636293833916611301227254639829326926213326014542631687212778702709275119458374584227297452062775827096763165392982789314418917325164946576445587242268252924145771560683717103822111207305721918938250868472954548324304554180805792024740402653289861662146999854653843488353423860723339019248414520641648680616224511285908113397247740984440394270093535263953287444284691954382768827840373680463238515135218792)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [37731153544924371531875638898500702575442800223277834574636261640041108302008538098026390475497362953946282439689]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 10 s18 13312 (Replay.Compact.unpack 10 13312 79381035489334084258304329602685456331446916553961885946763966067917798)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503031305702533362844685795779642752799348993528083928526077390089093736 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13321
  rw [show get s19 13321 = 3618503031305702533362844685795779642752799348993528083928526077390089093736 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503031305702533362844685795779642752799348993528083928526077390089093736)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b64 : f 64 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b79 : f 79 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503031305702533362844685795779642752799348993528083928526077390089093736 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503031305702533362844685795779642752799348993528083928526077390089093736 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=121 ∨ z.val=123 ∨ z.val=129 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=159 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b22,b26,b29,b32,b49,b51,b60,b61,b64,b65,b67,b76,b77,b78,b79,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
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
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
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
    exact eq.mpr (j14.mpr trivial)
  have b61 : plus l z d 61 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 0) (portPin (p:=z) (d:=d) (t:=l) hp 60 0 ins (by decide))
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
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
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b22 b26 b29 b32 b49 b51 b60 b61 b64 b65 b67 b76 b77 b78 b79 b86 b90 b102 b112 b113 b125
