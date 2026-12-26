import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (.fork (leaf 4489617) (leaf 101716973625397)) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 4407807)) (.fork (leaf 70926889590849) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 56628540203047) (leaf 1030024147065341137164166103072)) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (.fork (leaf 123709890961621) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 53418339))) (.fork (.fork (leaf 130306960629837) (leaf 97318524526761)) (.fork (leaf 107211444477955) (leaf 139104396091565))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 4 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 86322065858587) (.fork (leaf 462973264647) (leaf 9328181252))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)) (.fork (leaf 4456847) (leaf 54516201)))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4588023)) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 1198399711211152762293703704676)) (.fork (leaf 1000319630567095617528907464724) (leaf 41206341687))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),⟨(incC true 21 42 6 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 59930162339885) (leaf 56318661))) (.fork (.fork (leaf 103915996946589) (leaf 689)) (.fork (leaf 787387293610796814962434359326) (leaf 113811198713999)))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 54225993848))) (.fork (.fork (leaf 135804115935383) (leaf 55794309)) (.fork (leaf 4407735) (leaf 43219853397))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 440421933773) (leaf 4489677))) (.fork (.fork (leaf 66528440279127) (leaf 106113677893777)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)))) (.fork (.fork (.fork (leaf 38118957065) (leaf 99509627953189)) (.fork (leaf 4473219) (leaf 34636831121435))) (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 125909316427875))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 123709085524113))) (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 139105066770555) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 85222285795459)) (.fork (leaf 452503003883) (leaf 99516876496949))) (.fork (.fork (leaf 123709890928797) (leaf 911196409186092210184163819568)) (.fork (leaf 467537224469) (leaf 70926621089857))))) :=
  ⟨⟨⟨(monoC true 12 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258280467) (.fork (leaf 460020114175) (leaf 673))) (.fork (.fork (leaf 69823350956079) (leaf 54139323)) (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4522401)) (.fork (leaf 4506029) (leaf 4538837))) (.fork (.fork (leaf 69827243663423) (leaf 113812943986823)) (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 42817151055) (leaf 53598585)) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 99509627953203) (leaf 107213323526147)))) (.fork (.fork (.fork (leaf 4424173) (leaf 141304358510783)) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 132505178579145) (leaf 4489723)) (.fork (leaf 119311307448517) (leaf 51809779796))))) :=
  ⟨⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588005) (.fork (leaf 55450203) (leaf 42334217805837))) (.fork (.fork (leaf 42145980485) (leaf 114912723574861)) (.fork (leaf 132507057856721) (leaf 57285435)))) (.fork (.fork (.fork (leaf 4407727) (leaf 141304224686273)) (.fork (leaf 62125695672337) (leaf 119310502109321))) (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 141302345441441) (leaf 54352341))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 476933612333) (leaf 140204578889951)) (.fork (leaf 96214717030447) (leaf 70927023808577)))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 4407775))) (.fork (.fork (leaf 94018647187587) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4571523))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))) (.fork (.fork (leaf 129207851573347) (leaf 450892194535)) (.fork (leaf 137996964618299) (leaf 1049843277505555235159850156072)))) (.fork (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307))) (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 112706183635021)) (.fork (leaf 1020129090227928585098253926428) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 44964896879))) (.fork (.fork (leaf 4424109) (leaf 4440533)) (.fork (leaf 48930482233353) (leaf 55614063))))) :=
  ⟨⟨⟨(monoC true 14 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 140202833862871) (leaf 53565813))) (.fork (.fork (leaf 4424177) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 107211712913411)) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 120407060602907) (leaf 56548065))))) :=
  ⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4489697) (leaf 54663675))) (.fork (.fork (leaf 123709085573265) (leaf 58384665)) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)))) (.fork (.fork (.fork (leaf 51407077454) (leaf 4473317)) (.fork (leaf 4473237) (leaf 453979579121))) (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 92918464454791) (leaf 53205321))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(endC h 11 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224751841) (.fork (leaf 16516610251866202171) (leaf 461496689413))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 70927023349823) (leaf 113811198697607)))) (.fork (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 141304358985951))) (.fork (.fork (leaf 4522423) (leaf 55528894341157)) (.fork (leaf 4587981) (leaf 136905641205941))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57662313) (leaf 575)) (.fork (leaf 4530727) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 140203907735727) (leaf 4440475)) (.fork (leaf 464852542219) (leaf 99515801968661)))) (.fork (.fork (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 70926889607261))))) :=
  ⟨⟨⟨⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4972718) (leaf 139103322218653)) (.fork (leaf 911196409186092210184164016208) (leaf 4571549)))) (.fork (.fork (.fork (leaf 57105189) (leaf 131403384741935)) (.fork (leaf 66526426865689) (leaf 141304358969569))) (.fork (.fork (leaf 35737416622125) (leaf 85218258542619)) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775308983)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 693292364427837485998026178580) (leaf 53823291506))) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 641)) (.fork (leaf 128106594902153) (leaf 123709890896077))))) :=
  ⟨⟨⟨(monoC true 19 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))) (.fork (.fork (leaf 57613155) (leaf 132503030833297)) (.fork (leaf 4522497) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4456905) (leaf 4506093)) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 123709085556881) (leaf 137997098901619))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588027) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (.fork (leaf 121509793800269) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 4506031)))) (.fork (.fork (.fork (leaf 76425118900227) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)) (.fork (leaf 931005867408065628105368862776) (leaf 4473335))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58399683) (.fork (leaf 96218744217647) (leaf 140204578824383))) (.fork (.fork (leaf 70926621089897) (leaf 132506789388457)) (.fork (leaf 136901614297269) (leaf 655)))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 4424181))) (.fork (.fork (leaf 473577759523) (leaf 583)) (.fork (leaf 101716972740661) (leaf 88521223397517))))) :=
  ⟨⟨⟨(monoC true 31 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 133605897822307))) (.fork (.fork (leaf 123709085196433) (leaf 55073325)) (.fork (leaf 4497955) (leaf 58384761)))) (.fork (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4555201) (leaf 4506001))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 138003407855771) (leaf 121506572230797))))) :=
  ⟨⟨⟨(monoC true 23 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 16079778123998781467))) (.fork (.fork (leaf 136905372803273) (leaf 458812007165)) (.fork (leaf 101716973658265) (leaf 665)))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 4440461)) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 31338296188937) (leaf 52883652708))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 35737953558581) (leaf 123710025162959))) (.fork (.fork (leaf 121509793341517) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 123709622493385)) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 16516663028425121947) (leaf 132507057627309)) (.fork (leaf 86322065793051) (leaf 56531679))))) :=
  ⟨⟨⟨⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 80814775779332) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (.fork (leaf 54532587) (leaf 1044890913106887354177939357734)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)))) (.fork (.fork (.fork (leaf 55401045) (leaf 4522421)) (.fork (leaf 615) (leaf 767577834835439090877182820374))) (.fork (.fork (leaf 139103053652125) (leaf 434515632827)) (.fork (leaf 35736342732817) (leaf 114912724033613))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 2 4 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507192074449) (.fork (leaf 141304358772929) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110)))) (.fork (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (.fork (leaf 105015105904807) (leaf 141304358985975)) (.fork (leaf 54494462076) (leaf 4407703))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 645) (.fork (leaf 53778831) (leaf 4506061))) (.fork (.fork (leaf 66528440279095) (leaf 138005018599603)) (.fork (leaf 123705863938193) (leaf 57645927)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 4497955) (leaf 4587977))) (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 129208120270947))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54876693) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 128104447402121) (leaf 140204578857083)) (.fork (leaf 124808194449539) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 40669405231))) (.fork (.fork (leaf 139103322218701) (leaf 35736342749201)) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))))) :=
  ⟨⟨⟨⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 123710025179351))) (.fork (.fork (leaf 67627146567723) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 45501833335)))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))) (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))))) :=
  ⟨⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 114912455172233) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 106114751766673)) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 136904835801289) (leaf 16480616639220310139)) (.fork (leaf 46843117578) (leaf 4588001))) (.fork (.fork (leaf 448073278175) (leaf 114912724066449)) (.fork (leaf 58384685) (leaf 130304007577645))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 51944013910) (leaf 454248047345))) (.fork (.fork (leaf 629) (leaf 4424157)) (.fork (leaf 110512261111943) (leaf 436126442177)))) (.fork (.fork (.fork (leaf 4456879) (leaf 141304224555201)) (.fork (leaf 123709622509769) (leaf 138004616012003))) (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(incC true 3 7 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 114912858317001)) (.fork (leaf 931005867666333555936184696888) (leaf 4407799))) (.fork (.fork (leaf 58383297) (leaf 85214231765019)) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 67624193450011) (leaf 4456927))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 134705544077493) (leaf 4596271))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 30238650343447))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)) (.fork (leaf 990414901474535384244131266576) (leaf 55056939)))) (.fork (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 61029942616163))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 599) (leaf 123709890928845)) (.fork (leaf 18144022437905) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 4424093) (leaf 96218475782191)) (.fork (leaf 85218258313243) (leaf 132506789159081))) (.fork (.fork (leaf 56138415) (leaf 671)) (.fork (leaf 69823350956087) (leaf 4505997))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54122937) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 4473301) (leaf 455590388467)) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 106114751766697))) (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 136903762026697)) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(monoC true 8 3 (by decide)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 463241732871))) (.fork (.fork (leaf 125909315919971) (leaf 46440415236)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465)))) (.fork (.fork (.fork (leaf 54680061) (leaf 58384669)) (.fork (leaf 4407803) (leaf 4268551))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 41877512257) (leaf 110510650499207))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 4 (by decide)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 141304224751809) (leaf 35737416605713)) (.fork (leaf 16512106102483017787) (leaf 56351433)))) (.fork (.fork (.fork (leaf 5218911) (leaf 54335955)) (.fork (leaf 4506063) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 141304358985919)) (.fork (leaf 70927023808625) (leaf 4522391))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 440690401997) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 68725718491165)))) (.fork (.fork (.fork (leaf 38655893521) (leaf 4538755)) (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 48185458718) (leaf 127008828055651)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))))) :=
  ⟨⟨⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119291) (.fork (leaf 1247920940039705221737177612408) (leaf 4571563))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 452771472107)))) (.fork (.fork (.fork (leaf 4424117) (leaf 467805692693)) (.fork (leaf 141304358969537) (leaf 26941189365777))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 460288582399) (leaf 138001260044443))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 681) (leaf 124805778268291)) (.fork (leaf 475322802985) (leaf 4522493))) (.fork (.fork (leaf 55777923) (leaf 53746059)) (.fork (leaf 69827109511255) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 4555265) (leaf 99513654485043)) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 46732801155093))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 5 (by decide)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 137997098901611) (leaf 4506023)) (.fork (leaf 58384695) (leaf 141304224768245)))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 110512261177481) (leaf 53401953)) (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064))))) :=
  ⟨⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303956119745) (.fork (leaf 136903762043081) (leaf 80823165411331))) (.fork (.fork (leaf 128107668906121) (leaf 62129856897103)) (.fork (leaf 16512158879041675419) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)) (.fork (leaf 931005867666333557036501631032) (leaf 4522487))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478410187567) (.fork (leaf 131403384971311) (leaf 140204578693311))) (.fork (.fork (leaf 70926889590897) (leaf 85216110813211)) (.fork (leaf 16084264681195659291) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (.fork (leaf 112711552966797) (leaf 442032743119)) (.fork (leaf 57826173) (leaf 18143619719177))))) :=
  ⟨⟨⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 134702322573365) (leaf 39192829977)) (.fork (leaf 134702322065461) (leaf 91818415939715))) (.fork (.fork (leaf 121506840682651) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 64328208916533)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 89619526868995))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 16512158879041937563) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 792339658304644129070137147424) (leaf 4456929))) (.fork (.fork (leaf 4505999) (leaf 132506252353743)) (.fork (leaf 58384657) (leaf 138004481400955))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51272843340) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 1178595087880760525202285363292) (leaf 57252663)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 120406925860891)) (.fork (leaf 16512123694669062235) (leaf 56335047))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))))) :=
  ⟨⟨⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476665144109) (.fork (leaf 141304358985967) (leaf 54628696190))) (.fork (.fork (leaf 55810695) (leaf 4473271)) (.fork (leaf 440556167885) (leaf 4538829)))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 827006209981051255601953849358)) (.fork (leaf 139104933028021) (leaf 123708011454621))) (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 38521659407) (leaf 99513654517813))))) :=
  ⟨⟨⟨(incC true 30 61 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 1134023806189564056888371396682)) (.fork (leaf 112705109844037) (leaf 140203907735759))) (.fork (.fork (leaf 4407707) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 4243755)))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 137997233119339)) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))) (.fork (.fork (leaf 4506027) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 50467438656))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 4972590))) (.fork (.fork (leaf 123709890863261) (leaf 432904823479)) (.fork (leaf 911196409186092210184164016176) (leaf 4538781)))) (.fork (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 62129722662957) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 679)) (.fork (leaf 34638307647519) (leaf 96216999387271))))) :=
  ⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54155709) (.fork (leaf 1143923699357457876775989264462) (leaf 4571553))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 66524816023605))) (.fork (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)) (.fork (leaf 132504104607917) (leaf 123709622395033))))) :=
  ⟨⟨⟨(monoC true 8 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (.fork (leaf 102814740275227) (leaf 56695539)) (.fork (leaf 29139004497941) (leaf 127008962797667)))) (.fork (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (leaf 4555259))) (.fork (.fork (leaf 92919001391241) (leaf 53385567)) (.fork (leaf 141303956250849) (leaf 136904298930391))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 127004935774343)) (.fork (leaf 478275953455) (leaf 48934106603545)))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 441898509007))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 4506059) (leaf 140203773255855)) (.fork (leaf 88521223397525) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 137996964552763)) (.fork (leaf 4473337) (leaf 1049828770395719859609753681960))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 55237185) (leaf 134702859460661)) (.fork (leaf 139103322218709) (leaf 52642485))) (.fork (.fork (leaf 35736342749209) (leaf 911196409186092210183895384112)) (.fork (leaf 4440477) (leaf 57072417))))) :=
  ⟨⟨⟨(endC h 55 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131403384938543) (.fork (leaf 4522495) (leaf 85216110796819))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 4489633)) (.fork (leaf 57990033) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 61027123585067)) (.fork (leaf 4522453) (leaf 66528037642341))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 1084509830141125496230477217846) (leaf 5218508))) (.fork (.fork (leaf 66524279136309) (leaf 140202833862863)) (.fork (leaf 4489713) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 107212249784323)) (.fork (leaf 1218209169838954549289179250796) (leaf 46574649350))) (.fork (.fork (leaf 4538849) (leaf 447939044063)) (.fork (leaf 123709085556937) (leaf 4440571))))) :=
  ⟨⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912724066501) (.fork (leaf 4555237) (leaf 454113813233))) (.fork (.fork (leaf 625) (leaf 767577834835439091427274276902)) (.fork (leaf 53221707) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 62126769446957)) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 140200686117047) (leaf 4260159)) (.fork (leaf 985462537371051437238592258062) (leaf 4538831))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 58219437) (leaf 105015105904783))) (.fork (.fork (leaf 140204578889967) (leaf 96211495673871)) (.fork (leaf 4571575) (leaf 649)))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 139104664461493)) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 34636696870927) (leaf 4407755)) (.fork (leaf 70926084202601) (leaf 4522395))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 133606435217507))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 117110136348821) (leaf 4440501)) (.fork (leaf 121510330736797) (leaf 53025075))))) :=
  ⟨⟨⟨(monoC true 23 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (.fork (leaf 128107668906183) (leaf 106115557138605)) (.fork (leaf 46173003905) (leaf 443777786579)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4555261) (leaf 135804250415303))) (.fork (.fork (leaf 66524279119897) (leaf 53762445)) (.fork (leaf 4440525) (leaf 69827109511223))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 123705863938201) (leaf 57629541))) (.fork (.fork (leaf 99509896421429) (leaf 4465183)) (.fork (leaf 18144022454287) (leaf 4506057)))) (.fork (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 132506252353737)) (.fork (leaf 137997098901595) (leaf 4571559))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384705) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 633) (leaf 110512261243017)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 57432909) (leaf 141303419248833)) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 132507057823917) (leaf 56515293))))) :=
  ⟨⟨⟨(endC h 31 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1105924) (.fork (leaf 1188490447982663666200514658400) (leaf 4407695))) (.fork (.fork (leaf 54499815) (leaf 123709085573321)) (.fork (leaf 931005867666333557036501762104) (leaf 7129)))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 1262776220732490710621275799678)) (.fork (leaf 16079760531812474907) (leaf 136904835899561))) (.fork (.fork (leaf 458677773053) (leaf 657)) (.fork (leaf 33538661785629) (leaf 4587999))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 980510172086854270676569718796) (leaf 53975463)) (.fork (leaf 473711993635) (leaf 585))) (.fork (.fork (leaf 138003542139035) (leaf 109410601984131)) (.fork (leaf 112705378295877) (leaf 56924943)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 4489665)) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (.fork (leaf 4489617) (leaf 101716973625397)) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 4407807)) (.fork (leaf 70926889590849) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 56628540203047) (leaf 1030024147065341137164166103072)) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (.fork (leaf 123709890961621) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 53418339))) (.fork (.fork (leaf 130306960629837) (leaf 97318524526761)) (.fork (leaf 107211444477955) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (.fork (leaf 462973264647) (leaf 9328181252))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)) (.fork (leaf 4456847) (leaf 54516201)))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4588023)) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 1198399711211152762293703704676)) (.fork (leaf 1000319630567095617528907464724) (leaf 41206341687))))) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 59930162339885) (leaf 56318661))) (.fork (.fork (leaf 103915996946589) (leaf 689)) (.fork (leaf 787387293610796814962434359326) (leaf 113811198713999)))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 54225993848))) (.fork (.fork (leaf 135804115935383) (leaf 55794309)) (.fork (leaf 4407735) (leaf 43219853397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 440421933773) (leaf 4489677))) (.fork (.fork (leaf 66528440279127) (leaf 106113677893777)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)))) (.fork (.fork (.fork (leaf 38118957065) (leaf 99509627953189)) (.fork (leaf 4473219) (leaf 34636831121435))) (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 125909316427875))))) (.fork (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 123709085524113))) (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 139105066770555) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 85222285795459)) (.fork (leaf 452503003883) (leaf 99516876496949))) (.fork (.fork (leaf 123709890928797) (leaf 911196409186092210184163819568)) (.fork (leaf 467537224469) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (.fork (leaf 460020114175) (leaf 673))) (.fork (.fork (leaf 69823350956079) (leaf 54139323)) (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4522401)) (.fork (leaf 4506029) (leaf 4538837))) (.fork (.fork (leaf 69827243663423) (leaf 113812943986823)) (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542))))) (.fork (.fork (.fork (.fork (leaf 42817151055) (leaf 53598585)) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 99509627953203) (leaf 107213323526147)))) (.fork (.fork (.fork (leaf 4424173) (leaf 141304358510783)) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 132505178579145) (leaf 4489723)) (.fork (leaf 119311307448517) (leaf 51809779796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588005) (.fork (leaf 55450203) (leaf 42334217805837))) (.fork (.fork (leaf 42145980485) (leaf 114912723574861)) (.fork (leaf 132507057856721) (leaf 57285435)))) (.fork (.fork (.fork (leaf 4407727) (leaf 141304224686273)) (.fork (leaf 62125695672337) (leaf 119310502109321))) (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 141302345441441) (leaf 54352341))))) (.fork (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 476933612333) (leaf 140204578889951)) (.fork (leaf 96214717030447) (leaf 70927023808577)))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 4407775))) (.fork (.fork (leaf 94018647187587) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4571523)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))) (.fork (.fork (leaf 129207851573347) (leaf 450892194535)) (.fork (leaf 137996964618299) (leaf 1049843277505555235159850156072)))) (.fork (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307))) (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769))))) (.fork (.fork (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 112706183635021)) (.fork (leaf 1020129090227928585098253926428) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 44964896879))) (.fork (.fork (leaf 4424109) (leaf 4440533)) (.fork (leaf 48930482233353) (leaf 55614063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 140202833862871) (leaf 53565813))) (.fork (.fork (leaf 4424177) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 107211712913411)) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 120407060602907) (leaf 56548065))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4489697) (leaf 54663675))) (.fork (.fork (leaf 123709085573265) (leaf 58384665)) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)))) (.fork (.fork (.fork (leaf 51407077454) (leaf 4473317)) (.fork (leaf 4473237) (leaf 453979579121))) (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 92918464454791) (leaf 53205321)))))) (.fork (.fork (.fork (.fork (leaf 141304224751841) (.fork (leaf 16516610251866202171) (leaf 461496689413))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 70927023349823) (leaf 113811198697607)))) (.fork (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 141304358985951))) (.fork (.fork (leaf 4522423) (leaf 55528894341157)) (.fork (leaf 4587981) (leaf 136905641205941))))) (.fork (.fork (.fork (.fork (leaf 57662313) (leaf 575)) (.fork (leaf 4530727) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 140203907735727) (leaf 4440475)) (.fork (leaf 464852542219) (leaf 99515801968661)))) (.fork (.fork (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 70926889607261))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4972718) (leaf 139103322218653)) (.fork (leaf 911196409186092210184164016208) (leaf 4571549)))) (.fork (.fork (.fork (leaf 57105189) (leaf 131403384741935)) (.fork (leaf 66526426865689) (leaf 141304358969569))) (.fork (.fork (leaf 35737416622125) (leaf 85218258542619)) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))) (.fork (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775308983)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 693292364427837485998026178580) (leaf 53823291506))) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 641)) (.fork (leaf 128106594902153) (leaf 123709890896077)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))) (.fork (.fork (leaf 57613155) (leaf 132503030833297)) (.fork (leaf 4522497) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4456905) (leaf 4506093)) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 123709085556881) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 4588027) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (.fork (leaf 121509793800269) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 4506031)))) (.fork (.fork (.fork (leaf 76425118900227) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)) (.fork (leaf 931005867408065628105368862776) (leaf 4473335))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58399683) (.fork (leaf 96218744217647) (leaf 140204578824383))) (.fork (.fork (leaf 70926621089897) (leaf 132506789388457)) (.fork (leaf 136901614297269) (leaf 655)))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 4424181))) (.fork (.fork (leaf 473577759523) (leaf 583)) (.fork (leaf 101716972740661) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 133605897822307))) (.fork (.fork (leaf 123709085196433) (leaf 55073325)) (.fork (leaf 4497955) (leaf 58384761)))) (.fork (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4555201) (leaf 4506001))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 138003407855771) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 16079778123998781467))) (.fork (.fork (leaf 136905372803273) (leaf 458812007165)) (.fork (leaf 101716973658265) (leaf 665)))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 4440461)) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 31338296188937) (leaf 52883652708))))) (.fork (.fork (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 35737953558581) (leaf 123710025162959))) (.fork (.fork (leaf 121509793341517) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 123709622493385)) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 16516663028425121947) (leaf 132507057627309)) (.fork (leaf 86322065793051) (leaf 56531679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80814775779332) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (.fork (leaf 54532587) (leaf 1044890913106887354177939357734)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)))) (.fork (.fork (.fork (leaf 55401045) (leaf 4522421)) (.fork (leaf 615) (leaf 767577834835439090877182820374))) (.fork (.fork (leaf 139103053652125) (leaf 434515632827)) (.fork (leaf 35736342732817) (leaf 114912724033613))))) (.fork (.fork (.fork (leaf 132507192074449) (.fork (leaf 141304358772929) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110)))) (.fork (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (.fork (leaf 105015105904807) (leaf 141304358985975)) (.fork (leaf 54494462076) (leaf 4407703)))))) (.fork (.fork (.fork (.fork (leaf 645) (.fork (leaf 53778831) (leaf 4506061))) (.fork (.fork (leaf 66528440279095) (leaf 138005018599603)) (.fork (leaf 123705863938193) (leaf 57645927)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 4497955) (leaf 4587977))) (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 129208120270947))))) (.fork (.fork (.fork (.fork (leaf 54876693) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 128104447402121) (leaf 140204578857083)) (.fork (leaf 124808194449539) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 40669405231))) (.fork (.fork (leaf 139103322218701) (leaf 35736342749201)) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 123710025179351))) (.fork (.fork (leaf 67627146567723) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 45501833335)))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))) (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))))) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 114912455172233) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 106114751766673)) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 136904835801289) (leaf 16480616639220310139)) (.fork (leaf 46843117578) (leaf 4588001))) (.fork (.fork (leaf 448073278175) (leaf 114912724066449)) (.fork (leaf 58384685) (leaf 130304007577645)))))) (.fork (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 51944013910) (leaf 454248047345))) (.fork (.fork (leaf 629) (leaf 4424157)) (.fork (leaf 110512261111943) (leaf 436126442177)))) (.fork (.fork (.fork (leaf 4456879) (leaf 141304224555201)) (.fork (leaf 123709622509769) (leaf 138004616012003))) (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 114912858317001)) (.fork (leaf 931005867666333555936184696888) (leaf 4407799))) (.fork (.fork (leaf 58383297) (leaf 85214231765019)) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 67624193450011) (leaf 4456927))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 134705544077493) (leaf 4596271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 30238650343447))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)) (.fork (leaf 990414901474535384244131266576) (leaf 55056939)))) (.fork (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 599) (leaf 123709890928845)) (.fork (leaf 18144022437905) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 4424093) (leaf 96218475782191)) (.fork (leaf 85218258313243) (leaf 132506789159081))) (.fork (.fork (leaf 56138415) (leaf 671)) (.fork (leaf 69823350956087) (leaf 4505997)))))) (.fork (.fork (.fork (.fork (leaf 54122937) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 4473301) (leaf 455590388467)) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 106114751766697))) (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 136903762026697)) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 463241732871))) (.fork (.fork (leaf 125909315919971) (leaf 46440415236)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465)))) (.fork (.fork (.fork (leaf 54680061) (leaf 58384669)) (.fork (leaf 4407803) (leaf 4268551))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 41877512257) (leaf 110510650499207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 141304224751809) (leaf 35737416605713)) (.fork (leaf 16512106102483017787) (leaf 56351433)))) (.fork (.fork (.fork (leaf 5218911) (leaf 54335955)) (.fork (leaf 4506063) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 141304358985919)) (.fork (leaf 70927023808625) (leaf 4522391))))) (.fork (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 440690401997) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 68725718491165)))) (.fork (.fork (.fork (leaf 38655893521) (leaf 4538755)) (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 48185458718) (leaf 127008828055651)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167)))))) (.fork (.fork (.fork (.fork (leaf 137997233119291) (.fork (leaf 1247920940039705221737177612408) (leaf 4571563))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 452771472107)))) (.fork (.fork (.fork (leaf 4424117) (leaf 467805692693)) (.fork (leaf 141304358969537) (leaf 26941189365777))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 460288582399) (leaf 138001260044443))))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 124805778268291)) (.fork (leaf 475322802985) (leaf 4522493))) (.fork (.fork (leaf 55777923) (leaf 53746059)) (.fork (leaf 69827109511255) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 4555265) (leaf 99513654485043)) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 46732801155093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 137997098901611) (leaf 4506023)) (.fork (leaf 58384695) (leaf 141304224768245)))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 110512261177481) (leaf 53401953)) (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (leaf 141303956119745) (.fork (leaf 136903762043081) (leaf 80823165411331))) (.fork (.fork (leaf 128107668906121) (leaf 62129856897103)) (.fork (leaf 16512158879041675419) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)) (.fork (leaf 931005867666333557036501631032) (leaf 4522487)))))) (.fork (.fork (.fork (.fork (leaf 478410187567) (.fork (leaf 131403384971311) (leaf 140204578693311))) (.fork (.fork (leaf 70926889590897) (leaf 85216110813211)) (.fork (leaf 16084264681195659291) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (.fork (leaf 112711552966797) (leaf 442032743119)) (.fork (leaf 57826173) (leaf 18143619719177))))) (.fork (.fork (.fork (.fork (leaf 134702322573365) (leaf 39192829977)) (.fork (leaf 134702322065461) (leaf 91818415939715))) (.fork (.fork (leaf 121506840682651) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 64328208916533)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 89619526868995))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 16512158879041937563) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 792339658304644129070137147424) (leaf 4456929))) (.fork (.fork (leaf 4505999) (leaf 132506252353743)) (.fork (leaf 58384657) (leaf 138004481400955))))) (.fork (.fork (.fork (leaf 51272843340) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 1178595087880760525202285363292) (leaf 57252663)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 120406925860891)) (.fork (leaf 16512123694669062235) (leaf 56335047))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 476665144109) (.fork (leaf 141304358985967) (leaf 54628696190))) (.fork (.fork (leaf 55810695) (leaf 4473271)) (.fork (leaf 440556167885) (leaf 4538829)))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 827006209981051255601953849358)) (.fork (leaf 139104933028021) (leaf 123708011454621))) (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 38521659407) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 1134023806189564056888371396682)) (.fork (leaf 112705109844037) (leaf 140203907735759))) (.fork (.fork (leaf 4407707) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 4243755)))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 137997233119339)) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))) (.fork (.fork (leaf 4506027) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 50467438656))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 4972590))) (.fork (.fork (leaf 123709890863261) (leaf 432904823479)) (.fork (leaf 911196409186092210184164016176) (leaf 4538781)))) (.fork (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 62129722662957) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 679)) (.fork (leaf 34638307647519) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 54155709) (.fork (leaf 1143923699357457876775989264462) (leaf 4571553))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 66524816023605))) (.fork (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)) (.fork (leaf 132504104607917) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (.fork (leaf 102814740275227) (leaf 56695539)) (.fork (leaf 29139004497941) (leaf 127008962797667)))) (.fork (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (leaf 4555259))) (.fork (.fork (leaf 92919001391241) (leaf 53385567)) (.fork (leaf 141303956250849) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 127004935774343)) (.fork (leaf 478275953455) (leaf 48934106603545)))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 441898509007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 4506059) (leaf 140203773255855)) (.fork (leaf 88521223397525) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 137996964552763)) (.fork (leaf 4473337) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 55237185) (leaf 134702859460661)) (.fork (leaf 139103322218709) (leaf 52642485))) (.fork (.fork (leaf 35736342749209) (leaf 911196409186092210183895384112)) (.fork (leaf 4440477) (leaf 57072417)))))) (.fork (.fork (.fork (.fork (leaf 131403384938543) (.fork (leaf 4522495) (leaf 85216110796819))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 4489633)) (.fork (leaf 57990033) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 61027123585067)) (.fork (leaf 4522453) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 1084509830141125496230477217846) (leaf 5218508))) (.fork (.fork (leaf 66524279136309) (leaf 140202833862863)) (.fork (leaf 4489713) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 107212249784323)) (.fork (leaf 1218209169838954549289179250796) (leaf 46574649350))) (.fork (.fork (leaf 4538849) (leaf 447939044063)) (.fork (leaf 123709085556937) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912724066501) (.fork (leaf 4555237) (leaf 454113813233))) (.fork (.fork (leaf 625) (leaf 767577834835439091427274276902)) (.fork (leaf 53221707) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 62126769446957)) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 140200686117047) (leaf 4260159)) (.fork (leaf 985462537371051437238592258062) (leaf 4538831))))) (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 58219437) (leaf 105015105904783))) (.fork (.fork (leaf 140204578889967) (leaf 96211495673871)) (.fork (leaf 4571575) (leaf 649)))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 139104664461493)) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 34636696870927) (leaf 4407755)) (.fork (leaf 70926084202601) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 133606435217507))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 117110136348821) (leaf 4440501)) (.fork (leaf 121510330736797) (leaf 53025075))))) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (.fork (leaf 128107668906183) (leaf 106115557138605)) (.fork (leaf 46173003905) (leaf 443777786579)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4555261) (leaf 135804250415303))) (.fork (.fork (leaf 66524279119897) (leaf 53762445)) (.fork (leaf 4440525) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 123705863938201) (leaf 57629541))) (.fork (.fork (leaf 99509896421429) (leaf 4465183)) (.fork (leaf 18144022454287) (leaf 4506057)))) (.fork (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 132506252353737)) (.fork (leaf 137997098901595) (leaf 4571559))))) (.fork (.fork (.fork (leaf 58384705) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 633) (leaf 110512261243017)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 57432909) (leaf 141303419248833)) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 132507057823917) (leaf 56515293)))))) (.fork (.fork (.fork (.fork (leaf 1105924) (.fork (leaf 1188490447982663666200514658400) (leaf 4407695))) (.fork (.fork (leaf 54499815) (leaf 123709085573321)) (.fork (leaf 931005867666333557036501762104) (leaf 7129)))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 1262776220732490710621275799678)) (.fork (leaf 16079760531812474907) (leaf 136904835899561))) (.fork (.fork (leaf 458677773053) (leaf 657)) (.fork (leaf 33538661785629) (leaf 4587999))))) (.fork (.fork (.fork (.fork (leaf 980510172086854270676569718796) (leaf 53975463)) (.fork (leaf 473711993635) (leaf 585))) (.fork (.fork (leaf 138003542139035) (leaf 109410601984131)) (.fork (leaf 112705378295877) (leaf 56924943)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 4489665)) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451792022408108281879,120139825651606370488345,14183886583664694,65204968782393498032838927323200,3961659608259595000986059673671,127596536630518583374,116292382422731106390095,8451416384296620163979120722,8451416384296690532723298388,559878120757257931113495510918467700,122368679916897112200,8151540208433283004430651529,3822993396831870252159535779978,4001278522268382470115626193036,36775956621,38386765966,38923702415,40534511760,41071448209,43219194002,44830003347,49125494932,51273240725,51810177174,52884050071,53957922968,54494859417,55568732314,56105668763,57179541660,58253414557,59327287454,59864223903,60401160352,62548906145,64159715490,64696651939,66307461284,66844397733,68992143526,170744811687,118212059720505757864,118608380885760872617,1901354979499,1907260625068,127989809984170758318,15624128417435833,15575371702440122,1038482444534174224814269,8451416384314775299976958169,303476245283290184458277086,1761687081184,293746477541051749406670909783456389397697630440,120541450474,122688147692,1439801270833192475938840372119165069064391943890276596,146312696053,170726461686,305741993610885359085577106872766697719,150605435128,148996395257,145238757626,93546141322454630607524528180994954336668687929598,133428187392,146312433921,147384996098,37322139533397152902651340084777222,162678575367,54766539016,281811264703101614960239757234191733001,7962944238798538692620816653,955396255074551249113358,329669071140211767414142190870798504209,129132171539,133426352404,114098213141,118260847290719539480,121467608145554379038,281815159004974887521045105129060307251,121503834853592469813,1344012992422486294958008871585589908982561201649193281,244597424051107799771622916636940865859,252573684006177816238196290913606439236,4480886232084468765333199606135119810885,8153984033592630577723019592,4482700129461215894136961126892461297994,8560440773122258826367439183,281815158975264327168581929053797486928,148461097297,145775432018,150606221651,1840079802708,959924146214113622600290646,3644632100508856551023087980892,43812342201985809133755960339599712,15324652449206628,1797660381543,1803565961576,133426549098,15320253865824619,1031704150026294503215470,1798198038899,311057201673539447808240220712296157562,148997968254,126769088193474859392,1846523040129,1852427899267,121503641340619854212,1834710438277,306806014093868873628156406454910215135405183371,15223485031092630,25151980588367353846827924534792599,1786386157976,14682447462109594,337644682622688423273093138116352283036,121467801659600867741,15474204284391838,15421421283807647,148459786661,145776218534,15131114779873706,69235813989854400959545846600108,119089606531404501421,126764729727234609582,38682501290526603175637321275183071092642228,4721985020816235739213540194724495856056,32129357318943664109058115315831225,88066000847858773580431274631656733483131696583098,730416145139295392617681729139864373028979547398476219,147924619708,70581075010332554258768285503936,1051739546661867618931140,567179788214572678761046820105851340,147386044877,3693336544184603087,122688934353,133428318676,15175076990783957,576414167304315092601760240004043231,5070913132336882697309108834784,127197027064102097377,8536047980341835442569941475,129132630501,148458738150,147386438119,69927305056287634861903425376745,122296565148254540267,572681748346290966598018158214353397,127161046494980149751,1051739115552189626388984,8615850366254026133736362489,8398524109233535368553402874,8345329897430965788102201851,126372767029025149436,541466486057549145621905579438117373,545036269375954353880857889208406526,546821161035156958010334044093551103]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 248958174316989889225034134781743144520454028935683301190054134901648226222882781455505442587580807086017633198959632843944922688959381760028615675514530913528853899744156461490175274272491205933208927716411678144753698434852066978003364573375910427681599688350013461804846348532644768816703435649705083697729013612013567830192070623818596289558355361823750393325336050698600747084204478829286538628584178226932194814497220207101479229654809491630055291625282022257023237402803446040381355921168752531037381888584703634173394153460211050921931685549434840732932019108088940937736964537937475747369624181702716311620081425645657342319255337297672219940232182723309514940458698942191860243276785803710064965017526885502226893274120449779338188260747360936861934591809083579367603709296039540305441754735863291728461985627835582662790626232907133524692718120685073169834767683071375074134549313565934513010343052717068969756688106677046932080993467099906944622955486729282821128201711507480636677019535989874053317822388640839520681659895930238092250418817049440060770132661431087838919524694569054311655446973925485441963605844689038853484641837575836374231994501771423030681249558059692478685211942521433296497992230737306289551629178592471880966874974761453614171392644695162562640865323057952892606508713287031812514739770666236233893970037363013638062758297355036699337156761849721331728932612537968540840792917292375893284214391309337801982959862627942379692295604428812799932738159726549619954272678733373642835283682732452236830805822013766737139875188142612617089171692655573820993456678744721953531394424830145696934652254645714391537997786442670965853206400933613657743782515135812829187634500375900829063860403335205809362616938866866582085721619128389889205885313257278676971195675997532626640481515794074563597167283041852029731007175277925710991983648911843304915893449579727093810970542831003508116651060332530507687574348128050357592388440635529892017692370121846317899823628027268696269591427477003828190738703064988343768562082412106707040008534329436565137108610633073943654143390069354506755519935963163973246569954226093056490368080015422038551621770071011613134560086539867465751035460346507283918043700168099915367964623388620436857787240301931212716953892631131360614290200456675357601721374181795242771166404345558901777688837809241384899555941773691274432509712440067257619251716085612837238140846297744234681228401497253050707409114176715238573960515835057615309517661375261234551642154867122257131104195147886254419025856213126061909863727481426790564775330316373245254309244007937535209720691650777912348454440377148096557219052608449237846836705171137998574498962170323801360529476508996371604607923286439646447539970690131538073320615420919253783105472660050208351087943080830368798167330820365198855582343355611963148642621317812072951550788365949529801079283872201247496844099573117543040429927211427826397336586695207963467839476276276457317000203352388948403477827197769105039633883362851207493090308996604018098793860888114324102607235941638376502144764292730201536042458077104632087040683410772350064218867755722366137015811714896551769129196325907616344934119771069205958027095329965721009890744607207624445120175517893425987966614959953151811793164239320773665976810745256105319340351105484035958179631744051084819788079256226162092662069000613959657821496845811397899093126877574677169609799413950044612957178566)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [305740289611161949215212099532488086017,38682441475266792854423040603865357403099659,128386126751916298782,8451413137669663191098036769,38944454999495923014058473184825896,1041729071504341245628971,121503834854666342957,126764681347112178222,123918058929422537264,4971874301383395579727426818609,124314230557874655794,8451413137669733559842214452,244591987909763624186192053007472300597,121936281575574475318,150607008311,127161042247548441144,68800059097207241285037682954810,90989004122520579011160741663113041916900956967483,303082807363423605350829432214898610757,69235813985132034476676201386567,20402606667,8533844405090736984523903564,1870148244045,15122317612913230,70581075010332608579074835452502,123763724887,225985960004830868458990729612585734744,244587119903656015021492240195308130906,15623750214062685,145237971557,14981562944295526,69235813991036703948119510979179,129131385452,4736615763168766612058005986942802563695,7988688514827532859311526514,133427139187,14730843690865268,69235815202176403069772645077624,69235818830280045900932190638715,4498792517521652513444419076240152007302,147387617927,36348306535165232635871158169145995,200237143608161020100471015685572772423222267712146,14590089022247571,337644682622688421649509443652269511318,303082401606292808860307489078749958808,297767761025218769955777777254577214107,281815078043705989663732045959830704797,15623756119839390,121900248380509000351,54762345120,4179563652427549416711757435553,679528484558416112003433817416777509577858674813735591,82949852973047826185738552011429001487106198213289,76006292801014731719675900597689718104484476097196,329669233399475295934678516137870135986,738882773297307725045615522933574619929870211503232406207181460167,25962128096455789640779783696323273,76006292801014731719675900597247140372899712733899,334986226591506927531424716490396046029,46710264526,285804709538530755002259443106014761688,148457951961,14827588903342820,127596536656289436393,249914985150582943811691784691282252523,4377165559075484365479127977774660326126,2462637306782041491953628750174429647437622488961775,1038482426519775446143731,36347989618887512621907166960292597,118657212436976702203,36997412994932236559293698757726974,1798197318399,314843287451682364179987028236702886542369755914,1785849221899,122296560900822831884,576495316749756603471949587488772895,4646336825053666954309271387596708221728,8451390411280832438460289843,1845984662326,1038482372476579113145143,1845986104120,1857798705977,1031694024579704590013247,188762951406608727174109169737261257536,4480888184989353745416208901944534766401,2308641085631612934034811810755975228691269,2462637306782041490006458007101983588485491207541574,36843219267795362675362925625846765180785493,4391787067029118440081069855437744116566,30506011840789485154589468643824473,766336932783065860375465984920075613780220479194403676,212692057483966287548131021742082003807,968383087201198362727264,8451637450077511537241461604,14836409692427109,67237149145333539506497916461064902861678645089128,69927251863552292394157164565354,127827493551936701394209200815059090861320110257721317652581956490951732506554413158863762,2504638410930206115896554092240310257161130,4437086614293784211702045217707,249914984625687902164601470992006288301,294727710329787096824906945048943970012180353968,229802758305416460281746265836757765648376350916846425962260382158200019981294,64551381168364061853456919532529,4991683760158820886944415486962,25151445798269497118827035401327604,2463369707872201144949461135736944555560247511585781,111273696887662824231926,14183886561088503,128386078372599272441,20314023268120731445785442739861681979925171024770995197,549169008486529995406523277693228031]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11233604063882994096974592169449050092847756590527325441220681230094128773840904603931506038174961859388682505459820438464493948751314419080447847916453858268031439855441370311636069652512725678588602921852779207885690766351526664977705663193121043681432172522133665277270618953195727595642187729540352635957613274822837250311204061718235838100106685706094034523132079430103139412681910148331222284412163836243367703393232474921817905813073747408092227658988408810761659324846680281571052578259486306389675015915637393979527536601928191423948247181310185526502322064243584695976339910451212477723775006330549397319177378555244039959636635612018976110395707923551148626135962297806850237714087911046873526912352379304972470810863781695904978358689745068953502917120200747400033328611039994016239937418041875859289551030946877864239036514583804099541634741614103281331759794502899312309580845080558865692870608726231558414375894672926072352925326569280596246679047138398041879194261491477668192740841040408983085623481073928358246939506216171617787538009904274377268151294036986677284233081954836959241375114348617334615110695760762891044360730461273786033863788278977049408476279493235428015611017974043907640458840650785071744488137624996318821986442455068384966626900524376119670157361132033269846363377526078780820664665486737177482095542427925156911568364799678008666146782886670936687406243405255464491145082677555521407397902410788028342266847172834748638334412386330319756206362374879871920495517810775805835532727010123231026047879520190016797255515214392901820721272271346890541058857045765291635078893669991007954892115024580666436410709718885452662427762930341576494871119911063760054776533789705306175138439328283001715568715821048392427784262107265461238845342223200548244147244812644128291558106627785701446079338308506826933925389296362166568718454086849750034478562306020491844750015600516545043643558098119480723896256329144766905291816826171399839127210376456073158574469824370940797082655339542811326939491230762596059015846804397234519902857715596164143699473155711608635423985128241525179932038598708083370982018524340956658083824233746452169094153333123414310077374183166383458787142826374749470926564081282650709166304622252624785529434319086323661709343116844185940506930927115069011018713931947255342743411061145578541543552551242622204502332935238912326749693708525249390645873029695456937277671112137734641101693823974704497534699487400340301102641561174088545498212728030417947286365740726887565359789726800846193764810948101827047941043833471873715561495883957409097036272181695959560830868809652671947575192377614156631392135491578872973383011228288778273364951288834710230963800349122912223414323811927348828735243013657591742593489994926086787150886299845807523644978942064130696767080575744909852859969065307404741379647586630929717205422854353645499169002671224676710415231374423125425048544919610966998141981932701324710505920171440452479471733370260221252469409728674557588453785609407716091748694486297388429769375921537343622884901470650938973504128560866227084206533904006462867814514160299918975486084633709334009758531954508374989436538202140247537907825667799265422352746922631664954172633734610573726778058813558392455431394)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4480845342746707803565624928476527203347,1377623211850386526378156541195948244702251,283144549279841255679351079270186554412,4575714142308998702820921644077,9833197860365142662722582444608522269206364668666198791222,124314375698778887225,1904775372324983351891885083626957955133112950715669356433520154572454038111097915,2504627775564628150260699779065922270434364,3169205088571114717585278276670,147385455679,559878120757249813249022404493907015,2308597880853466532602515460541891543831625,20317618562148565466964223804550164036153524618826716245,2177967339659789561440058879420840522781785,4338039321449963725856814863450,4337971620718603565688125330523,35988392738107821196961038655267203012727904,148459983972,766340221607808311697215778141785238861639856645051498,123918058931033347180,4912455596463784758257938601069,303472702211391326654403698,303467979844908465599124599,69235813991036703948121926898808,8451637449356935600889205881,38682441475266792854423040459743572257477754,29857420400348812579478538015904891,30506536735829361033118351235912828,40891873363221060489675868710016127,37970849813664483375029323816408192,29857420399141067405525622757692545,36348603640773775629367404450026626,36997363477330665144080504037938307,36997413008230420575052420924675204,38433018487753313394195782588405443281425541,25962752096817538778953089885312135,36348613544294089912409603643020424,25962742118342495460176383590798473,4516285764802221305012859180171,3307908780684086572792720856205,2693854246634682870958395888782,3644650234838908665829292250256,3644650234838872628229737813137,3644650234838908665822849799314,332327446071478709594743429250420479123,3723878398533908756916214699156,3723869935610413541557664486549,2773092081736095763897082582166,4991683760158784831759117456535,4991683760158820886948710454424,3723878398533908756920509666458,4516285765982939033117445461147,4516266421989107470946063881372,4516285765982812925730270483613,4753961791930654664802058638494,4753999269073784576075503768735,4753999269073820604872522732704,4753999269073820613670763238561,4991675297235325671585865274530,3723878398533872701730916668580,4338039320564501984921908876453,4120096588261364548656664417446,4338039321449963725856814339239,3961620920271913868842934473897,3961659608259595000986596545706,3961659608259595000986596676779,4575694797429831507103957062829,4575714140242945341170752361646,4575714142308998702820923479215,4753999269073820613668615754928,4753999269073820613670764811441,4912455596463820795857493038258,4912455596463820787054957565107,4912455596463820795857494086836,4912455596463820795851050587317,27585315112239720600590357585597622,4753961791930654664802059719863,11107018054345552226680508951688139331301643451,82950254462697279297294167165133973337140950111420,24443010694355593273983278281930270071191999677,10125714474249002219938788087332641783094023358,1367954215628293306848521123869823952851515063000110279,8451637450077511537240413387,1762224018640,1774036620497,1810011362514,1810548298963,1834173502676,1881960846549,1894310384854,5486784809631421341623958738135,44785719597174923942692205560665304,44947978874004137306083783570953433,44461379309302662587322272380753114,44785977091124784314196519618745563,43812421430149504133847051557016796,44786076203709068153779755927016669,45435113311025921607346067968169182,44461557650050641426996599906440415,366887698549772077062344155479580447968,38803181887362579871762539768573828396356833,578212002633638396551788109022762210,38803245693227757678421519636638503999542499,5397653126802873961831221794021,44217812128272677170821682524656871,44217990394058842542234905365320937,44218069622222537542325996582737131,44218168734806821381909232891008237,145236923630,145238627567,145239282928,145240069361,43893293574614250444038526504080627,359576944572955039761373216648038552821,150606681334,150605960439,150606157048,5556109451831402637018309694714,45515886342906384077954306606961916,45516064608692549449367529447625982,147387553023,5437267208060006130627993769217,148459918594,148457886979,148458673412,148458935557,148459853062,5476881289317138299424765744392,44867027501375695995801217406473482,44867086978116139380684467528078604,148998231309,148998493454,45029286778204909359192795416761616,45029346254945352744076045538366738,45029465118952888198867122942448916,4482841781572202090898263411151802995989,126332283006326478102,69235813992955435547764557419801,123125328637445149979,124314472455802131740,558093268712135992523297119877666078,127989809983096886559,8615846824533484254498002208,118693294010553799969,119053577582696928547,123125280256248845605,1363491687994655660569698359465573878940638447817857241853302056,36843219267795768795858137866298572786439468,168599646071640627519988157730390065953971755997251940488494,554523564621892117937061686239761712,554523564621893003380777224298435890,168599664030572747042127204301256645119276212950531869611316,169678558850274452320550527179237041949848262245829054666038,124710789224084608311,125539504332078912825,11390226340086831988391354465916134362805880796647944990775484454205,125503519518209742142,125539552713275217215,4586521565253371375722615702271308928322,127125013299914675524,127989761602974455109,8533633080181671171888518471,118296880485785015625,119053577583770801483,119089610778836276557,120710959421247788366,65442658106082417486884109423951,7991968198422224904444122449,4450269448009926083992210289767984797011,120674974607915554133,120711007802981029207,4453598765664926688139461968050586981721,300704261058283446787747518862065660389543253339,298786750894781312776087301023970678516867601759,3049092192575986951805936803254530428999009,2967424424514961720574726897470906058249572,2989202495997901782236382872346539223782759,3010980567480841843898038847222172389315946,3021869603222311874728866834659988972082541,2308641085631612934034369088898206199453038,362231181011123784804736582377740342641,961889436930902973355381,364890286119029095918406233184148297080,367548092994263448296351810618861720955,304413576891686010984105447355374998910,304413576891686011279253352534727824769,38620203875944978200125131056846211,281815159004980933183323050765439997316,281815159004980933183323050757386933637,2308629782568803804637782431802339120911750,281811264752620426047860531181550572935,32291636405231357677767748917237129,32291636424574613711617968346076555,36348613544294975410179332346221965,36348613544294975356125141701498255,36348613544294975410179333151954321,34238985495089327422093531833013650,25962128096456232452716146101065108,25962752021863695240988312292726166,25962752021863695186934120842270104,25962752021862809743218582783792538,25962752021863695240988311486993820,25800473008111698387069222691640734,38782482959815115313539482408293792,40729594281769365617581106337093026,40729594281769217737377141439010211,40729564567581497429406656335910309,32940752740710725539804434764240295,281815078043705991434781679190300431785,4912454387537766925862673225131,3723878398533656487157964772780,3005520094411442905564027346306787143685550,3016409130152912936394855333744603726452144,2940185879962622720579059421679887647086002,2940207153290293597214317723245588744934836,3005544026357473576047363135114132470994358,38803229741518084215638617454737763683702200,2967408469316297797656129390274429104002491,362234994638955640049776236956856423870,2967432401262328468139465179081774431311297,2836708798854573780420862062750483572135364,3054520755248058044302753289776961766135239,3010985219048204716938492022647257755358666,3010985885609848797614699641591396532917709,3021877579969678622293605116270857345144272,40242806535668758144696185444013522,212681753306747125441132805437084669397,1132580026283603082657536178681931587917271,64571126554218657544724111562204,88065688626536958410237262300772928968253761656286,9278111914186125189591546844328878103845934559,175756991068504940342545984981607121294364928513505,6277775275733387951605949695092331403087179853724161775075,8615847119627069160855279076,1051739150345100409542118,2415140153840281348649304045378882678240077372560871,128285350109823019194969492106851390957,281811994919366157507995793282596869614,2447661063330048512720323292452462393123468067575282,19721992341941682805469672339437155862548620504603923960,5980295741405584172093621442412580850017480135890856600831280782388780488300031]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2028291072730424501046315379873534454011259311885935634887872684428817092711456702203420183285269504668756393758661610580675633796796366767947822916252047409850404165836692202018682367822108559274363892656431108258327326761746365630437955720501372025910658445992832205754066946030716610489375532675637097583059785548255144256782955144644932687721993137916489805009725436539526886563606291158557211823336209969191797383985203468407418539724995853079806486289905717723036351473624906280519921705904953226173045885073841919894840173384233721607605422336536859657344313281173067674197132536524888737828055636630084781169288267884208629673538851620111420269103448580441218649271712045914547499126193090206731944927085714522036610841451285495365160221485247287783534242353120670875635131886528646182027397432648434489883631468913555731224032623728993071560614724334596005528975105883674502257427033343507569925322945232163553170354435642023324157679203850737598913355276704316183341123503535117311132348448476151929845073459407947784352069150083926223493477069629370990864318761023522539219678274193531853630838565930124213400138042215091919199494132070805549887870966166416877825499256621247357909836757906260043049843016843896453638101859446263982758351763222621456943124014584884197433163198902738332441989444570264690332069596426151293700549676030495950138897453154857661191196853340073590364117748377622360363503891405956651181018246752851510176002924984545294574058911545483021768441049670983103131474216516665391308627758072733678444368142561670255346133968336334979739840580834394524414450282513650111870116529846295526444982973131833702424640237904147497871148000695769003011048855097484539138224337245044765635973353248652938069743195175773488374744536818048244031575493178712349438002368482032811954675440795636535868665522809137823079619825579653189591661359793345946654352355322059369999862782544156542322716826723928780054248859036086947257352648710254083391050195679836151768146131037392258369891547705151001930518136733033256061249962777549485326667279905220369033954859071464702991003636271768562876329420562511235549005091671905540582591119618072235364348022904903692034979194043282327962105786372890064197770191060779365663778658891065036986675649078744026181006129625221174429240015323792330283288214637465719282824374257270852259161669245785771439890409219372289481173019967653992301176097972361076732185765371645749225938623291005908583250873786188960894805782180972874944077268525401053741173138008719430645854307506095376495803264302414556142062065109699397863563516103617754449458235990360477319317567177224490741829642512067042777559646668915206321938708955369632037934194341926677605155645603319786975118054704956535047402309650352642243620488947945575105784084214910323817407389316500314528209551228758176663657239478791786143583011168068844278339818209298650843314109282447712975615035385811319100787075724613800774065409565677717108177784037949910221550133521358340238864920148842348017827810039583882398988142415521302979162877754140711744751511586552892055571930678216202440595627866530945194604646629465241386286343287007050227747819588373670686178471504734052665849171016985058123845285663032512708788273542149664057907881387190996880492255812833435957207241099397207127283955626535698393003644711483884653179948719406259703300373186967982667421068242556541346820031115048438897683028019544132196490476819161593869417532384956215792681766244107677226023890143131493236561770129625859121638105630175324238632680650396341743107112544701610537993886613508975060238129356216015922122092010765636869158118617923441015166743905375878975580159590485148854578787854779381806084507578273392380332236560963805942636564028342356170681345257520410227717008847915350566057571481469428357295388071888946378)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [10727094632424679362617100890927222636284747510998670805345876678148,69909253375505328485190044751367,8533844406189608695457748489,576495772311708179106422151288788490,1051738321682768973370905,8424816769656296485252339229,2554350861391875654152300898329884454935702467024421,64551342482737834185323328935462,8151553195445514046972728872,69909257002875334939249959605802,8615847119681389467405227563,291121621600943313329662244648699139630,68344497162750221343874805241393,38803229740869007490613434010052008860882482,29856974733472189069246165476152884,317876058045839865010221306329915910777189340725,20449317397691727790729394252195893731620760012139370038,20712692780744147975120977248483694559225992342017250873,565232676908339335781865885956937301,536331906920242107869504266342078038,547040583466300097239977017287218780,117417871476646876765,7965365632212632336587396705,281816538179116166556351096657953429091,4391782442639730035315768994933244040806,1051739150345117590460008,65252272841234244872065558091371,65252272845513925525963193030252,8534839054684247048303482480,65252272841234244674155075638898,7989543853456819596862985844,1051739150345100408493686,7991961705168306560635377271,8151539913357442009743169146,24264446815160318049092466676301646862530909822,3724005336778040008708384888447,572681550304903623136531133438465673,70580908382810644895949970019980,4722649634814009722271933780220228703886,40242836246231324307301269732038287,559878120758468183801602772959041173,38944752140164938215969236926338711,38944752140167004341403877785999001,20051239430799790098600181884711547507184257189209020059,212686864563100137711684613937781184156,559878120776602071095822210579633821,2308629786381926526730311248731898985584286,44866611522087620568610942036580000,297767842768886324823196557418796848801,281816538684202956582497904739791148706,5556109451831132139531326854821,565394975812547989158280073147684520,38944762012252738395126713922524842,3010980567156293577258751758876491555903148,2308629782568823617723482925987616550819501,8424816769656296485252339374,8478009210553350222332925617,1038482426519775445096116,112692685562221422453917425194896618833640752834509375247128249,1390007563369841735866540662214295401723370691500011600625112765,6446390438482316129851888876087718848316558179969611916343821250309934203115202,93319692922339490690746725823019568450163023168758035271220286749513411,420225425039073637306765185619518162828056178760752179265482623738592847781393395193544,36997254528934768401990164135843529,44866938403547513268572046395283149,4333299087964581890869832687090734831336,38772063302727602199565952482831896971084956727934777858527637245300157083101537871636288582165747610982022608696211235735053376001796,2504638410930255651633488937574980466611976,15104907173815475203647870046254268063246803871159475494551668560759372045099090285931751751827707347965721,1843860738991146875445296636505647956939307113178646910955880364246104387331486997740798318722494338843,124710547331526498078,4605853698745940168118658172157682375755209209794055517887020505253939054852362075567720884567387110067246920,3264946475579461056117876516076129896652782891620791082308391422829855070100396057586407249,298875953875575435001258395411419132576358045529,52814663501193165556289658826157223266306292854345223771408761624114368821764134748,303747420935432045086235867252012619613,303084186567286325070975250232911173473,36997413008231601166673140751898469,2504638410930206119524807686988434405169001,2532094851959680904118541668563320652021181056069093372205383205415129452850892958471887065458418781051589011701273565067,1041729107541934894618508,1048517509358860717889421,69909257002875335211928843458447,4393631044447306821712476560126812985233,93319692904503988659438388788593048991166006771180553989048738125027226,2415140153840282015210809400599950812530511355942813,576495772315336434556851234006439838,69691379555961108270352457865119,8507248038050211569595914145,65252272841234244872074148288419,38803245693227757678421519348375142498998180,173107167482980780477832255412938172983331943908365554423725,394058244496425811391761891077099400815404093271271531253873657582071122657991562097402832924001149092342227840112563,38803181887362817565923407633934903673657315,21104781527141565415741002504247498503579405185023411222025381399526098138409986837024335734275606702767963553257075542142078031101853774634915839]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10070982132019503470319652443913209224400820871981008850797070674415515719322921917016794696717084451492497414495711019601311433736084726404799489533686763067786409379562124695653820756737936272438063164432388150431712289513066137285199758677051776755748686506789927464814806346359341826114680396497031648990547539484210389086535911955775721120962779273734577931209169803918302378971282830791236926777624913598123886943489092696494638803698151120916711041432814164148958651854684214630737114010902156256673005128112197147740589581155887335300925636908501736509436111255657940517207434343839448583594785836992735073281486328814134787215655664231450507060231537934011183103006443058672901212037497387699419750942315634425055534487980534311091821870960510495157289331802737170886779937131062070932134793183291817622973843707668781232882779190786950742849093864335877765695383866718996213093094655707256176535344905566904621012129292956633712019775486217857964292309346563586676497348456419642083805738749026353080950108307348229432048908445504776357660983026164579173824035412227624493619154643105226284424943191051255741873659338304255843233755000538349594718502359942920303022226606118152959287914111994420574003022831541838850357140321435721028773075634233831983402544081433240417992860066698635604080705548814723774374763855648246901171667541556195710129334703568521412151177840606094607073784274776997118623937995199335048485827600960429044211491361555345304744237463840290004415887965034023723751628604324958269153674377771220309133116599671168170163777579406807110875160303246615244569039072144981407817389854991246661390320322634512140710201722175174916733033617581873781762707442216125404926719812103967740169850461322048214962175444555347936540945792292119974617451430062220226793412006444598807877483424909774688406490935847653897333755455634762928370854693709246837754670417428970910962815389988751091460344632854502428259523844337266237307855730473672565938062934737146653707917027204697858986982013162760892661839281996791127733803850035648343260089304804875598055839285676154524144800588372139525832388507837572002745041197095861582379234726163951334743722339986881286865297384495854499150382220986118746234244419444063445271731868544802567935668871029644580655681253061727181061825674001323849810468633718152036730561173279719561417411104167681850016326125636904882571493041982775039647485709718234241341128031200377427827011401268683214192625504825080636908864261975854682547349509964699179505377386908212681533262928439912779747606075837075706617877440038554026441326960860496956387712587017668798467505844223955313255447381123869239818306890838979480463338292561629197901334308175458399752693898505175337497110226701640904676305173038670343468168678751063955953118961523497971795185032578283191029387979533995787921695262338905092347277206167433466243648816005146571285671070733734234037656999953435172734046185091555846781118665910150981565136057553618368234306803318890809866502443772066307122490496864730539531454531023893983801843346047687769521818472175144527942379616954199291317472252)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [314449995132253111934894078554256698914298053453513190651082372556033833131929064865043242908620981076682895448121801646715320040421431298,48102813048880104363661179894200360126243265423425867425602228734654003789938627519326648808375163473991536056326,8507248038050141200851736584,314449995132252698643783708027483386386680680930175590441641897560418440919151415933537886667713022771161703471890233356777001930199242834,176312836520297002203755662093546045947939369143907275258664989907291836506988855109382742310426819945702324226184508393897772579637549212086267123814,38803245693227757678420338756772017273739367,38803245693227757678420338630653635521321064,323800245917789473596680014482622406173700109901545488801159766004435258175081476567999544737626497544386340474020514053061226848155965558,554507184524500572511243687988435065,38803181890040095633605428129895940843411623,4732377635401158279003257374042039638138114732623350833462040751741652435155809953744195658782233145370599202782255151989657802987,3476801985232372845628050375706490102972295137411807892844774521607924512118697403435030786,212686865177129277234371782578858367235,52814989878483836185801756196552208837461953440467036442991793035467090440646400277,29856974723800044138110248872810774,694494991807790821156140226281227604784756183474116889,37484279947431151083997409745246490,7965372125466544048966310171,4646863663891627600460940204167673256246,309093609858359485366032918525795978029927516231661446606096491164030473819927690844354557864157781552904301468293440,1323520501884420503410255345146964778399463893898077939253221709,7965372125466544048966310222,38771942810734058852288654065283580772794062634747079518750658578645136263171490041881034544888331865427771847564761226572152206104935,567245862637950685594807562069449065,174235018351640168589523038835867598441484093300602265672051,304843548511081834755642163931322702134875953525,2415140153840281348648739536257307215911601737668993,131243421575694040031839815633780731744771004417803645996144002452274684189266646861309359411576281475,4516266421989107470946064964009,5437293811217430395471013386666,36155782737344481031261798849478525441772164343665259353731029823293436119564476409704260532721271545716822116685900352572491716204971,317619250879649080220426433107914459754585944199657704909235757402190317612313579269378085184652790457374735504381695014506986678119406008,37403100767231881279788628933220793,69909257002873137187027163322810,8533844848983537250784549307,4414224618741787434201776816143409620261112941627931016911024723825535225795150092352797117368207770514986949522825093833111476691,169543589882094612558196379389612553638366403626942195248302570123437027498199236605639101768703360752796719244073925351572717838966314545940615240179,29104014748559933506482371516480844638359459295256131035429237101980964117279946853335495566546674823865794941413315966947503147750166580891144460677836533702040025151934438516197530111]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 487939074701608195514867572936378466810090400011203216719506294121827115421082445277814779798016270653132624079548201946928527739164756470687887870488090312167707138440564496140363761487197476499706389619301852208042715027700769964422026279413916769145510655720683467430703818182515003296801856849160933143311612095586157020622200513012217139770398539071424741870517467091583930586324110000535636899878102195353772262921229225676127101957060999953453412768248021200114573999116200025271611341980145391465592340482037064893677143886433118805227091462740080149463047864550552750509946452676196743787970967684058153172217217999468341753899137261850944876234344119999027877851489694502734877052342057737488604551871142014626041887618821133131512991958821663460743994663817728350215151659271038177651034435525905652979096877709785378718812134379875194515784617101671157748863957915518103495327560456496016622538299220420500810129783676742782978621783040414798673000314621079878261402415833125433320628639431324693907249244153426809415766357433542550473003393063322371438311105228053545609175891309145476138292773863960471332519218462636974314713481555601465496339232676386710781781629542277647865399825313013483450762692604209958756567811171945712597844105295995834833413899701440008425402443606703242781213047048810064376168751855609303762212405896185443959738978067041969222153834129422946042212223127615102632795219876677811854549301745504731722416198412546073211831519469129883301415973108473512509810426533513488834850137904354826574085356887092725540623621126299139524975676695777774256150004701868151980526049447667992485149809958743823671219581584462006431809775560942605340485171591020389378056161708111543632241855740110322844872132950728616198787207921512274935498275670187025334276950371829156854574135201072665803442363200904007864233002284109607465759517315323897249967227400716490530915323948140778409381704285257911977912241704419684762772985994770701978212627875571301316853395039568814497922225195996360002018209112884938399705298430310327700439732515416302315274774413952580268848611535962311820722124907157549864591887844099308765735978417332653004020551957606166934158452052474169691852953072719473853256173460222947006197630800840303529262625180548403823638228729187202985948707797696098291629757791410680359482037257245917899668992272423259594227990482636448075783744114571432261171764835318135893817941044758649296676974022910743926483645146688098285687545773125143586545634145140245593901350049265990823724007796069800683927280251486577814244035748650565579645032964784802393003819898686488017585911452731227798131594733422546417028066535251850046596343276410374832854038587756064361456438861526446472250250071419550621290715313231993679402588155536224900919569414510180818087882105174534883944794723091492373748357136480)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [161562561265188049732697185686776405361684898526290459597422,1845983222487,8369173125208409307160058585,21268923138627950267276329494016416511377334763762227937,8525404828511029807126256127625842804225619174882846454945883468228988819613838382461278579637368022892826333970275070,2415140153840281348648739536257307215911601737669427,93546453385868145615297075396640019069253811706679,4646878104967265400450282054610588900166,51297048954964733544244289031827006278113355546115412520795457493764972043397339984,8369173124109462812522027905,329669314529093158654852810641228864387,4585639426092480403277681793924,25962752021862366913267822138006406,307071221517524085315119916800511417225,4677450348870318467740678905837886708625,10750195224851652970192670477069933422734220186,2529427459355003072871142133728968144494805503286174,30506011845625926320801134388353951,764474927069399878960349389390701086275497817366304875838046248926206598049,309093609858359485366032918525795978029927516231661446606095927124848567171502953779329090054344216516748423662246819,573443287033259053284940156826662859143651409608387603559353042035412590694512529968784401063834032380850,36348613544293647100473243922865075,1904775371441559819502692918835309204761653692801927407995710675511650937464789941,1904775369895541628509401025662883212378552004578604920952415026826922809056402359,2447293189861561212849220602577065442344032253615036,721433390388509215389261233564407209426924819348036544,306806253522392546193450086449609048916618517445,172567327356313205476766298999658166137889852662438702783436,21268923138627950267276329494024885042862877121948163021,4722649634814009722272059883210698726351,6263463461729107029993358845834682337636526997023376249811073564888916786977758,21268923138627950267275761576643993950322415440973568991,227086119760386091196284691375848833206665553261684473298293313979035456478179,721433389630262100568710741599014101175931629511941093,70000401192139127997754983499193411443523746794719125979750435634405951577095944180272500136690686951,3533908851531107772193948369274135243086297829014354808984818691592355779376969304851618803,1318699687751643532717564603807664819696476482152363870944074741,4722653366836945422578283156801408539639,36348613544294089912407404619766776,1679253699093487605404628431961561347854272781555178491,6060122885643745513945380205111658523720363692131758005927324868720352083680252,171420500470967392802798177829283956827146568164136431229951]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 36233414682799916785803120821015572661315370396121886345019810087963307704425189859948330281656875263785133067566632050371726200025080390886934341713250273544066848319042047514493783468368527102051272034955241843445071794677918411597190219481266412776805218165127629669163554100092189478655521732518126038557604869548789963546456123762163504345374160682514488740180594104981278904028524170476168765561776961796551718154315656135737883912076586908749260275527339196310034066249388203196010099409621491850022250955712637799439184250279782911848353511657889780214637185371715172541417711058555055410566002580604630992466450858644676986936353678210485430577473726920064437770370034680418368442696793052614028568910142446486475484901738714930827991914577331047159490956803426055124546916591033517348856629741389560688674446439532084104025738035056382840041717567782287646181190591926216548302255172242788390954943147576901636353026838046183865825000154422947282841125007744144873415905004358815700865959986619461496690753006566456203590227627084519206571668490895124178583260786380405761401790092382961849934389902259999667529371946746177802287635376932545149544332100110226618455429083830745331812942147605349965937211988660821409997160963929356796083300589340651338961562699346108423188279729571614981926041220078319327847890597518758173102340824910181177183765893810212492764764838350448245134728952587788557791479961274554644890700549186704314090616840099240576047823900461346163871212192225945466049121821489065928250653136480435698697501873700657714331663956401637762132301956386785578050101323682064439212439255192384236848736298098762316819815293024143554018280812184833952088040364219189034807985868232387860393502606831566013685980164416565746512227331374090458491947343624737244841948703684175428507196280696123704583653176080467519564826790574373585761923616738691513304258893048890070143857579363813011686905446378354731739968233942199725542908681264809301491718006753987512433191174593187864582150891215140728116313778700978602265883336127261165880757545184122130218457776453497654810753835324676959136101010914501612733936301083032541056572064395330133062383309929858644385602439950312661504619775979435481860567948041377066883123144445985910937172102739615415301514481149947263716655526651978741387782069367311807513406004135579235470807363994018917230538265605622330128821263959840929827018270632341849310594186740514352148044125956620732023256486795226963158201361338814967679160921158869915893223417488904314557159421053775356342096330993822109165374960566099470150681427944053626164265179044956166102995790023635801992952851878436689180385372391729268596612805911859687009405309716267349788779973766146171966151721111134417477870107064621023672182487165929589834395446572879937407422476113239558614478695030716858788923784609886858548868494604139126370219966569803163509431872653004314060883432636840101335278364849228002689760705260775423801766153708009592236541936)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [570911811031784087508575155484433413,572063841086713340998917828230527801910665571770472192997386401326235717679270046538935200417938190042224435172436197779807489,10750195229504924530900638385899874640948468998,6277775275733387951613925712262623883757730664175192907015,2447293189861561212849220602577065442344032253615374,1897364677730344614825814695267908097228319914837076932445988397594891957716688157,38483127561227945283667802232922775866694996207567785521093260344964750433943950925653519018215760441081992420646,1390610165232244311442085812995781580323222023820558607347359026,20721706229928632765811481404022543533209547232712105275,500313669666925972128464503626529142548865114562633695491164112243557953674559,317876188716927786628867845950215517285981265216,38803245692984348953718776250015560152554819,1390610165232244311442085812995781679363265887660013141227478351,334986226591506929301735660438549732688,20721706229928632769135362868149275509494318279295409496,45515787295616196732736859887934811,314495450295465962235179771065838172548026129195791269566968567604843930496264520237816444497616074813186787313030581845593588288180034927,28272586372760334384116970498446681333073912528310264857669046762740751730,20721706229928632765811481404022543533209547232712105436,85178064450114499509838274710183618680644041524826530355879389,4722653366836945422578571457546304429535,2601955210484196403982492274372411817725080003529901282269369463060143763769936153507110840497944214412429758876840300687140824110831547555327]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 27017370071562905581394913233003024075022870490165650065575748228219341479978357186001828691863296173001744125751163896962270012013101351362823496642248910250857328951988398636841446865012350396051807401221572381802143027482498083315356358008877651831700820875562309446237067708538416317544884607892195073893084851901713089817975140279912347724190598951823253302673430820862413941013776323940319725606873232444627648031384278881140079809878142985886896231504347046530988941268146024014854150497978499367504498980850176456490408392499490322858513473329291787840493494509285692461299138978291240268789115738365698072374422568295027986943013592960593843868417782184817336600760621585225067426861079567900938496569608788409439691667782203702592723079515838312812023473922853330719787184159839744811603642228188132534606976598594034266381889912131828239300447005823970129336894694854469965259814787286427238543808130335317952819674099137907663700211596348687393053984033998300336353437929690899140925050580389890969830937580293120783313208864204688850481080522764116939973818822007595788323046477569243915834824182143006918995226934181777153785546284271482301716599301322902259349637534699622968299078606402595043217413610092595609902660519890778921924329268665442926762764754139432820980289643210519438376404658283618018508293090414531696545227721768214009241156652591594514983961342192205009804918540695717028099736736755487298234357467178639852627660970569531185936562174270196593655474526360240386036629796422892052484787322665248675376857446022108271040194999416566220283149181266317190996352580542437685141403222177106423228840214295325691997036587032956734217241030473714428144132548285071364451217461536240813693624096550219743924766871729639758340492300203138137773384840545503773861663550560524756463368419708853818761270442802035237046497225415244548550964733750165605995395279368699143477737074100143804010996493438462689312483272375674137571896930078914180333473251181476404228575441194943532456178791979228762336972497605827910778978676801587182188886504359770639596632234402934151115282343950566200515407139585618666917336101805585411553299646149342478758542732187810597934430103108731168208965480179427610988612034049452962049582122355489141016933604910256648062436927861150603893846554510601132736851344427960511024525618601567822504465888391537094300122381381312392207767338823056925796347037325678040692401737904793367274048116429518557264190580236139584822549353161552944119592665213886724810596603774388403047395418447646792732231350332316053366643270658006199671000246408682386508023074760440929167868990878644395792517790641159070051709108284530673022133688433401026909493010673326203778315080484459552880972428016056171090991335482290534457246649113140791109450125907280941540)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [766340221607808317678741907752102808027208518245130092,570911811031784087796875900380323693,2529505155020585054420426091329334014980313973170039,38803245692984348953718776664379711219474296,38803245692984348953718776105847593370558330,570911811031785120832558426624696187,22068054025910384210657657361932157,2513356830341779156663386094637692055063538621587327,297767842669851121237554199064190033795,5476859528357219325319462526852,14986306760811437010399322061586277735288272090342785722812279597337596631657336219756915094298506,1904775371441559770137154464688063192543692725558326967863004155755809338797694860,570911811031785120832488057880518543,24309010183298216715825551722801702105477128081,570911811031784087796805531636146068,138254397739697641925968771811755958165,1327740406029882977559794104517733696351095984615365001930186649,10125714474249002219938789415768442064013991834,69699441624735570963333232795551,8533845291507447745933615009,4763902791749539125270043697058,766335836032264533520930661510751968236310306984730534,38944762043685252480997029288189864,5546280896577899459006290206633,2571157996416705850811686707949459252914671842664363,4736718648513749867438674265843366764461,37731153547163023115970815249730932114558725224068750385017550665110640631215349006898646383942838960961433477054,69691377136631531492494957649855,8369173124109462811448025025,93308788478035688450790806127877797507416497667519973280950371412451269,20051239430799757428834501483049223277414307628667477958,28200955834949338238780720845145876419779606481029963535556253423530353385454713963325063012300,175401517386083552689561918865833988542398756397006,36347989610424589072672802137448399,2504646386298061983148020118602669902372819,1436889230426796464964228655250209252182439183258591188,222816413831414596428843492007953677223316920378520707300226180544410979223425801035554774,111085747517962432178375463102555456231118549840726582411829208,37731153547163023115970815249730932114560160895181580386312539082856299685174903793079403411164739398575734235102,4391781955594356991497719325428530913250,311810386104683416773501146569926058254933204970,4753999269073820604871717429228,2967424424190413453934259055374921228197869,25962128087993308903481781278220270,362234994718233369408034506071582580720,547040583465091171420362388112515059,300704261041001291381635929591555497186759385076,8151546407043701526175358966,40242836246226749388602029670440951,2967429076082324603288062675563905038327800,5787361725185962923444386732569228795352118230907041456121,757343214718162339792506092133307110483648857649291260,3021869602897763608088399082635996689440766,578199692792449460533051700276469759]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 27087424724690012911696569019088409007571223938393614014406354552319070177040674411534078474309419954963610995278765707688531896094084137338395586583329350162469651195592248683293259295731738923067366604679155995275899652301751550225299240159322504013454922777557278718095093549830285563534704452568918869904315401132582117920495802602895985253767771046928096038977000891707317432808929077506866517839750492595643350009258932541747166988862013787297021625961658503765209609993998103597149594834327404853822708509794935905599756010878880743118890701440290639766040153787255729099417611690086610440844160336161351094949053284839715262850288961515651460143358856784716330081534852857606053009447240149540494333168306408321973524539361312581143708423716864717756821075002127898860667297511558012685629123829504777641540799385839827743038077988087728122606690590894346915810655551725636511916267566041771578269027483748427132277951410621923279455633687280741750078596332272427642060693418125149283580453881616801593574411827337170661771982141090450911054391300813846810863252470518052771256344049161788748526485468654135561616425685829536111364100794988441037467144824006584378206650488579838793081261490760247499335163051205337708354277049643946639300046305007100597213459899503193094741127987001500245784692459744508513796723078330699226698676549395650455582409151140229993993876254210808371701334439836958763411952356819993473923095596109712202465651985264594427405068675406731216864136185988720590558399076126292071345872316252883204536129779716594179898732823846282667421324634817519003707637938412983369114833215906084503576509931850293818441380239901649445240783050075724800799236663465916982738937946095490979826833212024365479371987192743845011703008142651624182031419964778878823129565871193689956383414845487923794489148582585229216486989077032795458520541949312417566821821622835722515100564240910716386851218573685408448934146674547768347127116855802074184799428158756502974508252704640697062517204976243685125515023037336072677229744326261113167686431955408186539077616776064686471633637694419251863725747100093775212353846028166538026709113422174123373365028016438337455096059472648649956423119880686347944910071218114052367282895937486093598189027818235004696115080882565071449593511276578046187295731501400351693135307295594993781862728674455860053184621987715760139544521837593735437676842517654044762249737860974884122371847993556127187632152953383075955733457216173905329420716873070755185875490004156946791622625080294285759084962765561563649005642457570949417595823436366784938162130075356697514918282482833853291659492476278227738887974921641249826001560708887120270092158015564632202199183208651166757798996396682325368259035278526914601224903178242313374317079485787906968912714690692920186998286445317544681344288460689362814442521144532062760934945785418041895864284971045915183043071590215154214613335305928687034777085455216897181905)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4446893415671782936603391172614,66777468166502003115732924735497,362231911494812392124038972763471192076,330331980851130362544312008465672577046,281812643986190080376190481306280534040,93181479624086525072266518985502425282892467150874,2314082280026759870725047651201911092256799,281812644075321763204737861099017478185,8615833542823565050775150636,44461270376625900805450058683555885,36961719940942547579719688755392790588661806,7991961705168310958681956399,249905248999747462386396920533100568624,24665860228734599432385841065344579470684856392,28272963882774789978893317655406653478521814471431749179890995597744644175,2967430405310508553880243159746167185711187,24130440885509397991140030107627313783273267287,86238410063006605020699875495496520459366093430872,8451637450077722649916711011,69909260629505039908664060518501,5387824571549370783819202306150,1355845140935403475401934685164535746666600,2308629783298970550369242567064440167211115,8533844848983805534307721338,1427333270139088012409233251116060234999889925875507173237629054,281811264752619217122040916552375869575,111085526832618237363735417769863255645050247288905900257190027,32453915510864520979688439368884367,22068044119972070678404813124149399,2579199288339713026758921670122583612676315926241437,37484091779335958738682413620371616,3169205088866370713557492834465,40242836246231324739686424162869418,2967430406040942752696154964602677319803051,13757311338027131986204800709333045023496250498891038498989,300738980751404878076663904919486010218451706033,2463369306447898535656774557263187660451923821174977,25962752021862662169265993644679376,764385595246623754625368078311044963404080393375235838621822299069214728401,22167975308038703154684886899634257970746990802,2414407975773923857791826499897623221525547006927060,5517606598340709382423324891613485657693107078618734764256,197679471065083730785768411406730410488587597488356,96083386888534760915270773686448251870842686098111041147584286976418029,65252272841234244674155075903726,11728929063541840933138914690895501290158063154910626165740672950519,38433064346607223384994553680562180223672570,133603073389344410311412588830786855164,4736724327786591513478630894235364532477,578198365717096877491844785788264702,8615837084598515163938791679,554506273035526762797588609878532353,2510084923373220425679951425082609582055682,2749643709685561103958167148714574402920707,18912126404731985309052332577405966712415985924,771894695271925661141175589101884641993239377931872445657238217102471569670,776974380583163516088727569416520532726243394135389850161837834931187851529,117417871476646879506,8451637450077652281172533523,559878120757253355600389289494290711,36483881088326772420108729667962225205813538,88819957362172412044810169556476678827248015417282801210304316687098151,720103990685620519046574994043286636732692644342923520368255114876928762153,3383846873827968605270435648741277384373972143979936842856291264209195,94521986082274772361382243247381330714722271462650132290057730254807352,20742921027254758223735471488765004087778017121306593978094445900562123745378258109719589452562233823300104848190255430476106,4732928873689221640759312125342170962394332643499756241111866514290540398630867352700324510299380340296449089586173510769126252880,2480176932252467286317821517381621786849070605803858,570896480361783624690214555511234901,36348613619248818948144110744543574,29856945022911246220119567628673368,227993396159517166349594043200043355331017370773728617427341045831372307013979,36348544258338844324355649970381149,3644650234838350151290476470650,4736722380605930410362078749169836007805,786912895322553176508943430790128243112419379193532862222228349363305947523,5980295741405584177516350774796129685257188516082950566418112789072740727497095,37731153547167945131102707417163298148276350784729391844699637112302749508301561078292883386383714970263705723299,2504645057800341886315318076258040196669862,235593717817999194216344900756010158572015882443418641306667459548480490480834068931965531570938283,1048517509090578806645164,69909257002873137182631265870253,29856964829951874786206165306417592,309096766574868808883455041730374132471416858445214540687162697647782345398535358186156691226570650698833330704589298,71211825802340018025211754043901500877289905999582264764636866888890176030887486461623624541295440924604145094299802313215]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 368549035587341320006030351726394119501649075235848784570760821728350340788870727982483075100830710214179329933490980967327894078675614026881226640392002510589422281340605664614674264495222856131621826948726938068327350297554291350488019684778451392304616355763649569700911408717356558433982116875102803635208226411143394775119376882302200629664789288044520507179723674636518173905735970067481296377830324975820766154952786847358465536365863516602045928472955289285587609475060151842784850271837331591769299513420799177255700276030196565921671936573816561494336287979829817831160308421962680786245544780878242482856831161403599535851407652199084893763990520519284489478942224879519174881428004933915583098482959211814024197638081392957893592738461587015507578978965800000315836039584585011420124048270029186910994338297666501429142273708775228358093403476750219781981807106526989563281889553046172301615082466558290766560277926790122518569967801502066466194339834019822040467663510667262001497958295873690708208838838381716950406044932367358940342174073336030110726752310194535961816711299036776892671627930368439890814158511932658336736724677214273857579614264035448063087245448314788888866697324529188512290489978844110966381955273770495490751815219111835758912044657485460105278132865695669789730996898740311734128785510200421399193098920371288454124907903321817464844614655048221736617813400278273382428314666919603426154525339096753360154361232750430193621256175698348937702203312710839571861497707643294153399365792843427905920139817056054582866451376912526824746925293088513890243533253774958453948741792655813326057652548692081031075013336372103428698520829757369059891117827677140731474182893138069932413046521902065125927753736260475315839532415798667994955603932155872432450599380962600412330841388613209890799110942600709721500551914267417711830569586958202990997690482309163127405073161225870106571305250292213625987974643498746415880780384714524126944254274822001844942401443891204495695571431290578773994999224849066913384956184959810720975019564465658574169421583082698123925544594908452290362350089176712603081695560828944280505720660814319230302840162977674069084960097632950283840081893737756856266896507936670204475602149953780436895367298958800604445579118345287709878502712425172393773223879179425824995559283214401586489945622705169045637649915227322018325436424513920756791587035314573728904495238960152211773948960793563565216892356012700188419137100500190498994657045309861993435892968510466181429195811789240877635810680483527886992454972807376533201616676230758489717091393703143221129450034928124128604929381922395424944975093538394735668460442796936166171729486310170571637372756435274475469017182188218731842818998786752814953686217533243793744947976428153179078012404490888537902835800394428594675646118123102172803527974272034576844763623600935839194487243887001163402574974561194422622087124380147676550307017854102924320778615183989779776707302904639222940229280889061514059885876639973251075117109743849350198303012294739038001273667481305680375442267568824913678677872065382892978395544967821859293278715601946680069715526743724941637934431962019455634667361553)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [281815158975264327168581900466495169174,8533844848983537252933608248,38803245692984348953718776574292325509276535,249909548930010604531152761171725689721,297767842471780715394705291442469250014,8377999079759867584547849426632783325256098868387813639115880731385901419662072490306492275205089,567164734880621997902429308996133859,37731153547167944630403328558359593517514708519661703894038913573423634363270175847651031930569028686216400315366,227086120083905451202092368911853014250901121345330206368780183752278779470824,2601583105544555710162063702748930460898982730156319407893707358713801655742052062633856672045884655447287134120193348004924989734242941510655]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 15888359676777522655056556540551771447483321170537524266800938623572496610400349439885195036949684272086562194945266429594456999370569936121963114126423125584905880739617582590728303576241876860996152823368037529444844542871026837230698909795715464081604175097991144430733337295469645298578131505295989554165621953074506103679830157567436276450104523098337429048012668229175782807507708969347902567541347417898029359983272583228928229577296813511619274759903827194614527981418295431821901624324551241010988626266182630847385456194730815118647896052656612955101479936277203421034686517841159114647144899180093902306329815976870454155940747564867871469197021634828669396704161578331711622744653093621126999363339273165427845617750787982498250730405317010541425310145984036325673758391522778655434547359972790145431628597280095118332749261453555171689999586405815048746079216355686512712294065806354091767696546547386654980761197748517392201141281243525461798459164539638362251610731816559537065050402034838389120156536451190437723933258340768852775374797026335560659652614491855679767017857456150263467936817351200615742522936266928607618170162777100613336754802330786170486878619481586167687310497758756668261759529570481698531284411297468161643301994090117665708669978276889919951971121973250352250864174478876516490847576930404890420240725818770432342708869067229943220014147881820311024178223827329578894130164845908719870355371250316351172808423108362772195825182410695847163533416705048251886402389812385199841745085996415755903773226609251622042074563365499543995341824543126479335351235120040513835577234421306708739088638181332302745756113331929438570662220213085552229357061955555983817316506497656506787654796210147051465442668450195209765881727232779675566865669915987381544159070630225893416466053007104050103404221194974411240423132930786573436244672730173080634010045218549760138011082998997332866697396972833950232849099657410073365142005398167559531579217432485148707349215789222537806457555977809436635995116122475698593800713184968061928254621881892559205083844256351442961881131351092620153917424061522823594191329030454079309269918281206016234412098383282892877846441235919468426790870385016848019428926731748137473934858305361121429063631605643490074441266723812712194523778282196285009964220511041249848623095588437273429176156658314446506034789848645419377674777293106277204812296817919628338410841920689817454207676514990076272338119105680415868718716973679077277019003415518362815289808474460218608202913795416876719294777810301764953974250066184625028795479145356315483188499342086113189045642093078804546213142734135902387939807920218212267563384398209481502681667727621380840280611513421437274165136753627008363843264894414686683691569062274343092645785978192467215758541464)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766338759793916995195297696270913834044454679795049475,4736724327756878534389499069343697642513,40242836246230734317731287641007340,367550365178822037176870511019734181248,309093609858359485366032918525795795889897482647184574892325076374759804706002286949415783611146576391166440209753488,8139014636096281775309505191501164957543898201780742896098454373901092801530882834614635075032315673542787690810942868,8774371986013142752607504757934751038315913064126720862585017802769618123460100300036432987262666752271368292134921638,572763808951891156921604470799705513,2415140153840281348648739536257307215911601737672108,126620033829580904105993624216494648837802441131644517954217034086734526551143475442284084074277986994655176109,20761723096559452591178049455148512255837156296555467934491859480044002301455783254730475375333991442806226711748789257745070769381156270,6384875891277244157182580867355205460074191937870915492876221634796238544151984,2415508027308760672502751156978991743322688485696945,1047463881906986056547875637760603914068282705019678304982257844136371078183612967363090048276054285971019014448562,5497676998130816099180077050625181905465696055494135601019924593492231477158597226668288181377493548731279325984488269235,5588459220407308979285167959015912791672599774773287990142877461495613620120126799916986650828748394367697796874155173300,45037000260215130383609215142903773017510009472334274884056412073466618547591962367762368436316217284871345330053861238482357,46276480201696846506644056345465218717188268252892302170215128564606129406160046141184598205890683443960578852600780035302838,45284896248511473608216183383416062157445661228445880341288155371694520719305579122446814390231110516689192034563244997846455,45615424232906597907692141037432447677359863569928020950930479769331723614923734795359408995450968159112987640575756676998584,45863320221202941132299109277944736817295515326039626408162223067559625786637351550043854949365861390930834345085140436362681,724962820113748822976709962755542575179074516482787512755274231929116927418,5457329343785708152466703313562634844929294402481178983631945541046283858064584083002199972732491395115093338922414089659,5568285393234755005928481090484639261404398948266809681448887935272639810573120228083942546506247317559604803343118083516,5659067615511247886033571998875370147611302667545962070571840803276021953534649801332641015957502163196023274232784987581,786912895322540923532724331375341155656893616752343699556657071660380300734,6364974125912620489427003964512170121621910734460378810366526199470328840824255,8497326629963096545625525063246806986068551127824284306509903858051542675100489921654607494350484174129641595057841600,8523184196511127950636895884879810339647861339459860543404468369707381592040767085535168802641050367763171634405549505,720103990685608266094947661934727185804271438109269394694627869171684320706,8664553383749383722327099187196787550039007653941854553818498905357158960274819712341867458438733306544057605419017667,36654964145544909956707524442617204990002748195358343543429022009762973992057454903458381605031632033266703047911845598913103350834631,3072287947094918135392251756997293125927237750994986565111344668666558789626059815660679616949804076943938518122771620605093763720654,48310539389355375413627436645814471537036364001122418433794532938194734710639404495,71212047158903965212072746256570818900052318403743377258252377824718851841735539979247101914852995658134368855197413909970,1263266402031103662960436144675781769176532,20742921027255960805987213201920529591318965933312167629976198054031869482989721818608935995043635031011359884989278028146135,2532094851959680904118541701954418354681953417375269538061649825823413266172005402839349630837900214860188474957960947161,799215546777335624332727714681260224180009654797203451727173335465090417630850262037090151426140724411432368653716359841695775014313111405881580867226819310739629567]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 22921285150979054067135647614767031362523558417488814076413544248118893750295717292923716763147824061262231755181309305920740509368012810841948327499740331930215633381889813820204739054074168762025140814234859807847809236481862818162201495559933611354207332714338752952460122171534420656464283928178904335406182189785143480311150842084540912842756080520511515311258934584730778007969460248081976539363525606358924432372841690752940174567183079712130488373410125934459083851614497371842906170508514740536092250869054436146832696874269385980981727935865596370876635631231253247565078403755406631188934982087481437977110869728938238416127714958171601850491973080343438787389699849425281142615229853475074153058969927060182087630244338281871393673120642808229839942154439754388680425482160249564660491018470994937817809850706758386552010740936290905513463207752397980958988231407548306483634176218279091138769033102039181646512471924673101994894645390936305069690819884061670513508090409562542951135005656430143356711300685873582723669082849355612795126910541289385182360120985028158950223309965863518061270654084352172567259984495019309979686939470387578200219660749628354667403546457498119285042217990599256524896268084939969692311450985024631842274008945280855352963608678283648877334056129138659486547550384788423795498971665432443920689840378413316810856063431442424465006082290027295328630864612009401811890619006977498901551662145215348429141054066331450756469452365645104825196069664266639229622410922830948274019896630337134161768769857820900607740504898082528692213215142881070615285593158474860860373238424897342293442941093063208338469967979057468245224584318197950371952276594679672617744027665924209406145049711616706350518827656520271162872052656056665285377473109139073516872027713299457936775721988927906904753024377565583318533684708912994242041703443299119484922046580840508162394845043864551374734826938672928556750788481275649715244307107846075421880313577337617681212067209244046166279012203865049299085306969269108839364164427720568551440583501557648883772662545546850815171766044743902508509997553430020703825365086951512648255917656630260081145815026328786020372010598510148869327914107293049555409336449602810057783928918062584098820706103585073280380362834502386610866202468019834821919670467215687139613146349121842886360852422389395133634599601415867421821140123663758652593447362985357732171402683745987339755966460840619638912049932678084561090124474381490408550992421955972577471676219639644129141174556562552374210970920754383916445511086951725800558955416073697941542091906136685149350563925750095716900214354219582022872399725540682958568524512994596213812378144589897518235274613943003775948370635595469550216467142388268877940096820059717171482868465096288378631950062996668021261496782175226301784009296334429608460308140574475700687593895763618314316434224992336986592792945869326462870814382361314117)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [307072357441423585512915204168990434844,309093609858359485366032918525795795897308177462760099583487852570944507613009251459780926691254185370601696935388909,281815159173340778526134768148231235310,25962752089563983969351706162407244,303281490715491378972355617363123007942254152881792769209345711231022280380215369912506106673592764342404303246020800027904026525,70517921975272272227784314983985150848291871518471963759346294142527449890108383195788226963079862407326290780082149631999]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 524474983443944637977132354642177668250424002648190244543673813998869309626943723781914196427998219624576099134025184426152943675304320160324323476868031054886363019879080300384647053746028257651301597644795554872319991842160569403712479053133798749740264569967010115743331840983305814515985711448585325142289875700428259155125413448756031632829568426173679491028822642527889269472190084742095179047662081986976865967009180551912006270620887134775164642040538142662311825012348165329857993844614827664262821561773060547356711934298271568852466456397821205010751584004832699702839912589756470926711145073204389775698513926228172663973827774403499166114736306004946972238875650577936249538549965368837974491273903239646129058828404645446513820295323801010134320473946626522335846283456335292283041837418212357545149864174597916275281763235080667297101880852697555072740854065090299076730233186441269989226670244673257806406584585141945378083594585267565472141339357237426276611541053370338225472724216735618379736963588845908691968891653134841574943623698595473745384174848536131633477940572898022121796728426147140132624389011434162263229558392668270544821250460888337586589475868664536054213209761139946919798954264698455298053029607659875648361383341414648699752675525623067169954238863394973028998881324357862924939194157601248286998726163910378870732630707733303912826411503384957867007764764085461247894707125022318466676566236830366188326310791771915102810698032261377404541099235727676066467146966291565876220575062690047271236705543956111472397735108664490811972521457338839379782964183228605719996390302281542343194076766048973541859892483044096876448176685549860937832236384736840007482637085068644054977226872370737178905760751284355771566361593766025476528000968749912351145551205922734015861868096335672260086806299360434205926501474558187514698273194647676986917290271286665486110538389147387764845522877910193759886272097150653075761617952248573362666517062832204518157404459295763068590176906746666696194201163890336799907818694755926964688900178433752673409757254150711419013849772517446361780472126473279955324411212426496967206489824002367419980367970355252882557584816064333933271302183026014621705446433695991778399502578504058989481024526998180145931616262947801973376198477374573375843967555323471008287374913842292340859896955646466564193439479747305093487744379786551017407313201087873653713232695185309715424403804470466047781684127981237962703247816802088069052604983962424572130565383800916909289258062194734974248654743796850177971455549855396614013001124848461493960330932737600268569296540794190094281461956012015959328038425752744240646515075775382318869860022624772185962574696929130784145064442695373782897737349819372117934604080562626402927604068911824)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15812140479345476543011471479855029275685439821919485803023261771768750388667238600762139939821367538591839,34401264525766285732600836907083972,3169280052007283877461758486786,281815889340086509986270030249277532419,3644646609242095474844290689290,8497326780691825588493024806309956225321704876974548907533366633596496497569316734936803934914977893607608081518274835,8377999082745992868641555060489176579292203919170887071950560610008240556389842382483911210019099,3724005335744968292979558852892,124841914354396696348529669251761582795922216964399313492609676129695848207273993728796959,720103990685608266070355894628499549260548935766379560620439814875562223904,2341312180540010392155246969108659447474466,1038482426398829167847715,294727508881296651633551658858110433758533495076,744593651399047196331889463873907635030434517778503728252259863039431518501,15239647180803972224044528590227077340390615872314892894292236199114226061940472523046,34400957528725801118401359754045735,4437086614293658086721343990056,69691383182590831029883487758633,3169281252668782003083959249194,291121621600943313329644225852143151403,281815159470450015469990678557334186284,4912455596463226243725028272429,3010969266202954032273219445493379936561454,30506536734620435123429530490546479,36348613582981044359705234965571888,29856974733472189069246165207656753,673534864514805049275773363508446775258579705183185202,1017130215942058372673886991407837457155123449079979589819183392372370361927574290564856864025541333723308158462260,126764632968600561973,744508565767859699647316958663738747804138559434863881553682554827038632251,2836708798854504455778662081455089221183804,4912455596463262281318677260606,421299992245060050651767109216814240072523894793119878108567939392,6277775275733387951613925712262623883314972777609144674626,8497326630018140512409286779525466687555801214403401866249942604949404328530527055256603890891193609020722424940964170,4778957787636132016921345912543541698475980510493506147616366231916414337807250528576344277144167792020572564099848298673607911756,4912451969686253803995791796559,8533844848983805534306937169,8691662554417304413943820989928877437746075212116611329153297565593340846778897916478985871434524644934701684959062360,41524357311828503497881665786438613883130658471508303560895097418179848545,2532110859325752005143510856890270387356334169794519604748687186772385004035703678933103433520423833962344843281963264357,536268514481856377415954998996642150,536268514481856377415954998996642151,216635562774215914610273257465484467112397741556380159388006850046330048080931265993122410798898039371715891703809544440309197180,70971833087706938807600796728118960306465909381816628055918665248500969512730640501933967652570612095683687253456323717501,570245937191012102962794754628034353830552362944761684501747229494298789877367675543179010152125442946013795781588202930940288,4333296491816152623456018421842570226055,48984912517073504935774314381288094962991492750223682598588145900163489254848178570,1057835045952515577555423564498859093422452756973680159808824326361937470755654809814223612602606831598542895819148,19778852790949178232253936828744021639312806522118056333,20908427133701589586433119653836857479872940127224264826739566634075265830900097027567665818799200001809482965745927586949525,779403795321929218406076766034570919120605171369155041837709003750876752278,35988370805846128430336235975744103204923799,1041729053478947349440925,1071212344503995058148294065555337690089105606954239235514849898600026060596556463816156119576710683533891346737566,5659067615511247886032204700157701505971486207772043591406410625376110963098656968189126916814622282600981402126626433441,1393966071032206892333433952576040139663785,766335836433808604888663175645287968881095190911396268,93546855033423901963948141558262655476187488594350,11010178381725551038460144660317675635588444486701069478319,130748331338363032826886138817031792535754785895744906622676619071580227864637928982225610755127980570752166333,2967430405716394486055687212578685037160895,24309140885626566414948165253199162035877816768,2308629783948007657686096020698923003029953,1631361387635002802742304345586505555779840617553242562,181246631905597228484180724154094885702326861015491,2967432401262328468137103725624361966479812,8358188295563726065927707227665905016674541984830230245433544754184731005432991111888779117988064101644736882811185605,1020405772371180886312198145207979089675021675198108151364369375991548329894761878122351982340200235751036724292038,309095563882538086565570259026920948262142113434151805390935422051622345054838978988370984831122191117947809464166855,45036969968687645484471990287626348657261484164641629987651320696804301184434004309694302528398766692881747601723744680257992,45698025937477894083423905595659119697089888847605911206935969492078706975670315655519491738838481977729338813748768038562249,45780657933576675158292895009163216077068439432976446359346550591488007699574854573747640390143446388335287715251895958350282,374358228631133698299563680831444348260102744143304616111535176511307072307171337870318656029092742091019040515500916627527018955,1027320322086601321428835005362538795884308317562572165373707398228796315553891494368992261635007191956894559349196,8332330728997342189765168502570741619734983541030525401331258473751878667724608563243357517231275023788392202692045261,45367497953082769783947947941642734177175686506123770597293645094441504080052159982606897133618624335305543207736256359410126,5578372306821031992605457226032607384898682901746130356630452520484215724910630680856950499524617975368609428002478074319,84326678745616195887807081642116628676227798531538090081525172955435235762829629699937807101997226456798162168272,68477996388829160857570281114815198621715660211794269015904066056783225276224439474427358000688651520510493020501296916945,3066742608946247252775636195143769970157996557964170680470146154208325551699120998942398613443837625010356832071756448940728615283154,4626633635499628728261165075761171935260106738441093526486558814678581804172430367885822040778168999097758923984719894298178464211,8358188295563726065927506978881287431383962942917499765414705684286952460076791079845009073518744842469912769175071188,2967432401262328458466435182585465026750934,3451289536471875285792966622995159683392051388035591828383175009380839,29856964829951874786206165037918696,40242836246231324685605836648917482,36348613619257083251618719209007595,40242836246231619887554211526126061,40891863462119040783928672781085167,11010205320123730321662732990636512262117062784849701612016,329669314529127012267150834990901012977,206045024979896899937221063816768170483,329669314529127012267150881179784620532,2532094851959680872759927893805271170177580435131430465261673851717835344581091263523707813008206182728045331309230402038,1037271317134167058792178352447119993416571182595737830384485129581007117015730981801345827269184373178459813423615]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 32226036888590821758475940362834307680229221336429488187272281877176211831219467382128982123076563228774025400994811151607141231650997178182628704902105177085368973618236835917010341362060042184130051948737260685692671942957323853652071311997367893073073439449485973689986924640585440211294897937456812309492376600478823782226132465985677046030386954551505906620163609459595177511766934983467718623840010424302413338750110000544232798907964996747413992503921533584476489594574608090052732290760369618696460194047586968435407421344544879483099217739355543081491066847099573597163092953873769779289734209187298168229413797107342929753131447232508507996015155702161911886521275424996558627813597107197397787878215911325569372969986974952770408520874139517125241085209956006985790044658075558629739823028404723922566252793834205122265807449002372751989631572083195479283411203243992053120934712125190894860746013585756087015187371193095278248185879623387826456058594425823212259821588054524595447856691858682576726368274865110508383610635385763879245866158859952354671877433500226387349547101079254233728445460360106702383354164419027184407043212766120561813794025413327093442077885113809775468151007428327849324012415570108804496904558225850839838208576197381634546667139664246394879004992548751655768081383335807267778328763169918611047218681671498673441254661906047681047584874609671572771260983612549719558967852234656015307947490711103867609084588567072238769449511500048342087682948906227013489209526275839810207829841240247826841403092246673448690121172454906832719370730480609442252453306385804118745543185123884380645185076232269615247846557240583438478837979111258489003407654346422487346689254451645851599693365639341777763107342135751627821890358205559824294131004167006453525953437578127351347335959245284365487213278503949824484304277460143314138447698193777800726640166119503947956117465133989027571448814926320898749551655990634138086122623841275957740707124821477931158898792705307997641574374691809390831202122027099986785714107723896391697937026312256583963136280375467395012377337984105131361188308031272336591057732173472814560245734489965900755901405411219639217798014296343051417380346961675593479898748576562707987498008252202275546985898886554254637858130316100233789584058126995622605126393485420977048903558730852955376467297284291533875752056241156440266666128108818492151356662939170911863644708461063668921649975089608082755960598689476620094666804532830671749597351349941954799432386306089136218029339916666818289548351849793384140970928045530431604898080734985339340195539803051863028010415217555262685359030935406498657762889173099663046518641168947252004558918920139841354962222301872065737282974442912805429886272827341871422973842430060136462012589287567282818933695512361951801385270538073840843951217799499982377090348956731554152785787903253003295909102313852328282942301900019392466960497216123786741092383550316381897400345385861229627063950715419416197336503264568224076406590952807496763742571755876003239409677359929761479388439891736947618816291561965135451463502990794794461233091726812361260150062017861616251017511719014897453053473969777406207158317710913979762)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8497326630348417752127923901842329445692862453904739908278929286819336413255686332488011196439188323013576782872947200,8497326629963096545625525063246806986068551127824284306509903857979702196385240906230480255497513163746079408463653386,69610103450203569577107657305104824440372199658388791689505451687110580716647846736024757959513192782728253916614450326035,69610107143991307067814702288535721297507151481471251867471117643039840941084771245514900423462048321995620283230795704853,313496024868202528369443055187125654417523077168343663489454312876726139082154792192398059014806435479422883871600353251751762426824075804,1037271317134167058792178352447119993416571182595737830384485129581007117015730981801345827269184373178459813423646,1037271317167763229924845415605481627625097846767562512843004872604506953530187859869048241449897535577533920160287,93547390332982419612670688378171710177963742702114,679722338041351929434629039365800691089404168489452499965682544814081203967476396425411068036555453236167505808042534,163707095806919658788790017937275737327952018549289,4691530575880381931802841249019985701419,8497326630330056324183936505104538329316885038351734732751008914004816248674952905664224345471171674137225742551984689,362233777308130038105880238570134940211,38803199170247925010986973952662101699308090,4671464385503080918715212222575870017829463691140785027802334747265976636687744211196676731411836639074661035454407573148222466623,309093609858359481538077135474276265890817924210379695466512872294457851534734603065129710824283352982997682285029953,11010178380629424810461967471664912011051232221959120071234,11419244798079120831318392230103680640200485443,7988605723606300655203002949,25962752079892577304348280902134343,212686864563100137416446630164515629640,129500668091264433924569852249987457239961454541637361691363370742953741820045793246635520662236072197266451018,42188659967862248089618601730746955,48310539389355766336145119444733906293065064150881887182354131507762870439685237324,7303061835141179401702109651893475776504779244217532481063151647318535267862310083104175813159680305652673102,309093609858359484819320394316917189598609994584915702507012344099611162296732040573174437602657824349494128888883797,183437992320896606463027765201249770146413596060254,1502724033092785000144879726886449908735109491718204043,37897019305252352763076592128702353396523020318750409832577245661701060228233605869533365013086938372130133826726161099589795203623619,309096766574868808882854152770076464633765085949515671388450747261414290406313045449455456913883563300190030619847616,3610490558952389644796035611766607923755714196257145644290277101629909633339735456845335408456704658106669802724942079638639604797223318411555947281747282677746657498684185253096447]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 81510845813716975760649247660768667697597796675738984198685730813896364812333296566834753109975425392287648372801073223117005293792239566376369015975385403462071389495254422574286039845305658133975039648862342883613388377563666437711753640486813793582507531687723889683462699518058013096106145445240800786064157292095389539820630769996065134459159327818032232810104349738793848969026433535727606337876960189359594584191000309162340517174605849078037376785825957112014523479683877746626429660052271091156031645851503096587212586289527616139814502333096003534567807615956204983512144670494590198030690971964334204751905279584311797840045196673471974519518876669124146986097045975653858537878647130115744446531094217300896763504833737064997924374780763674992380240788719198385026846745630882523298282001234918462703807961554509776680344557231816151911763393713735326325717882269363906203119576372773661984658257190046353324861687175072751642014323653620959694455795490940300239074961046801406883805609294134520277861155917947364915709418522217183600495798760259210126484768163574266273160455989998246626148980241473208027626501826091805822801500983937977761496620667484029876618327494109783131414071112613668380685619271584982545564431413309983087387126093181460981511790943004507809005242886445130210714016993470997305604950104581369245022356497654293643282910974036380266726632283021769389441752457166916600788966439938502572541296460998694978632885549565547036469387386484161764653960394350399335968083724171714206444255096730684087867659649054748461894899665176229684105918811645151820017165979884725612362425118091199439882745714392977383711255202924694222247888320307190366380361065747808650407946131314741453809006334745595867324181766572201553883308877251154975509867842407911210853215085753196764606182738001746257979954063723514620168018416674752973281639123229337304016687840966768474321826748761636042052342271690493160881247280032039809664262683638406344964874224426589292732106809905966344581534846360236819618485856594503685625050501691702960417877755661384569751321236289065042176899285447718324264757739100879244391708509629696942228882533948964429741755752755247722711801476215907105923028343575504341627613496722768510952352332035071732828432211496162702257518469086032819064452591443420312261406481957865143030025309707761489023130808505586280269849990420855950427573832655112404095391903742469490968544641278046092789604855505815240046856663594149033737890313629497785330946176308535257615470088680953251408932473770435422333498867782553727066092758376114314681591987967603971231742227508791183806477008302841189974491927106997533200882517987832810603697353207846620116362145830260482671616693199023390248200904272080578297271383074479134560901897092485352168666608779965607891665785624896313129273208490209116829882858685162125346539167187496782905473473384120847956)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11988727863983207518968060860911739836302063258651852968841596105060216425505855697011072959310964578595760504857434532313208592415735616527606590506,21156333212605306825463717221703859219499424083661508005094947968187489727069856101362783655337903051236998165656986479340607,15239491554426785917189675494914038268458510045287092631018136696543628547956775431278,367552312408999532496908908421600160969,36348613544293647100473243922869534,3010978572746194295286003095155909569457440,309096766336340466767982657061803640534641777310791007938771413494588179389147646215867891096579312508790008371588420,4362539507723420772659902177168737807685,309096766336340466767982673360081108443643091434509080853608114839014338536460863931083640455226254072635059815427398,38803245693227757678422257218138090881068359,38803245693227757678422256947869334532697416,298652467260156622977315474555640023863689063774,25962752089563983807204523095141728,200602429868966107324317363068857245199511615286627,1414231471745962962198852329934513171015152369959823738835324050202033781396937668696347933078763679034541555634313075631120300748145,1414231471745962962198852329918834957753141846341460983240444349339184295874982484301440519305518751725954906055858791293009835175382,1984884360947006154407192300405301245719632504775517051568269499066074568026338736380774997072462336127800338093842556345466505888282988285141806115016260151962053104070863454823296853763796475,5787382688965448797915844878277382667139115268832584642046,290802604940967299896053453750661070421867212287]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 21377280143513324517480824627996914305584250932946559965999900122797266709570977350208898056039929951371808127090166640046005986086434877078258153789893737245774304529065203435671277573669935099397342184769354555729419628626900346933640304255765223159439945149344808977089188302628819011313788491485771085126813489364131549416381431757384410740350971022047453405454557347693401128157934206648196266162172181461746733452304108782673932528677788071857658517490171710715372629250903017163378048369574664132007433086834777123504884851320411978430244438289251696708288135690577206369812654097971719092029161411508038453797941582112786052167806121124945971679602950424214214664429062256302436689876021607611716072321874252662867861406517062520583593511419772586149002450782521265090509015888830065607392072238548918924719108723039815097345586989550158304770231639327355270969275949377415039129792115263692046031619192376890270440054815668648928568150177942754310231477295934814812827008325467456268825192552045476563131418931024947011376802542722602460894599656494479716342086809556165976697822416749020125378959664767022705081346144767373722744592376325389382022846109456180133245764318085118277772521827107983535424650849749005082191714524229247811370913770960648259529675391811739460916612308497418747501027098930244926942664936055222571898427903219786557233144950696375351093014128962320138177876651579899770304680080224662405018810908846966206155212578828342472536068155356469548154323188042699878512072375635514216376015414911338354933042979816683381659878983205094198580266057551083153119086009809270937763181169347930918889949443002034205568266075294190707645654657028132779302527855506096841435174071295767757579324552097512356619602688433025198138930408249891705422234364860017101809142899435962887697704252185906757277057077527258301785078125794407787834093210665000391395541970969529838057557876124561997573571153286757158402973609140327607027658494207103303599659749668593969164866815996440702571110168865388646164451178277524712745229623259827090754949416138354126494935054641749004031109988519011143385216090947013161855659954345698450104432446219291028498469319863987919570178823941614721939500899920740295361781146429268134639157793269834592759338204968827810197329343790629011215542030072336835486307583603185374543769336950143095436032454156671683961515591501835496790795055393822270155956371652867031696365433471864169539930073562324224851455162487367773644835704117391982222510612296274776891953925629872871032960115178956175643123209550692475306202988242282609305761747756559553292470860316847312821255242367059875448244577899168362661568633077719497902330011882098549690645945321384666873475619449170704958330672636644269287003919442493499544278699866125258778543107254322054930671248655249298118344560509949)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [37731538859416560884763507942114702213701388831873790916488590934130166027685790658978723818883517252068391890939,36195386763324221282579822775688791307126127456710881453505568276799037186613310979026168302931029568540611442691418399813629,205433471251025479630725414949701284262918016927223769359027329605921565381054404586222883546484210406194902074778397579556094265100163198975]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 137962711164439796789831828916048425520892134791917184021175342012487856704224200028986327120283922567676019917319144628454032050768738579743808648957381769199609386865621392659642135141017610874905042141866714881414380381778995952541090135266770868149879165934137357235822758738324188351439996805137771998757190473956224167250127442913055541094231122969089155296844133919289912538475047108916858918028032412778381630538625276055678106992155040361018064324384874105768027691761174204376215716044708459041124597535520418563056281222790546182484265074501650257290126933384256211820376106406648636480400827901305028990028166759140250592013347075674090405090352009711110199707442073519530953129231703364638450101081615676744452001713328712293988488219569967825372836955894173041930310766722767087763590264407264092134987768212430928747598559457464402537810205126084505299475146526574791029242484722874039110945422142162531736285566291312373310804195074401086659716890607247143326306873386678190643623147758229222941282785729632810021006357109296718045717637858749142489404829961965069683213780300803015724997574577114148573011400261260014421110411427994952760913287073914397228382743802483285177971559372332688137463043684955481379198915310473677001378303387389092313288886566238686767223599257345450292504904324193929679008207591773115068844767202049688853411302447622486919996950599659721771985852903008083120683317321604763799339325955821056600374717425529503399061164065614643724587122840412755868996220504343934454423672471414918535215523363551206526694933391699073645076699317729160066021383090699905497454171641070149580474627535652121260277444348119712553658152311160628092519213757799648282175197356406006862440001883637146775412485611378406313828400207976546873738107760718504883601503982112937585025513185388085745036539678632789800961579440287805619044445245562906025772458930928886292347291643169776290284083959723334203532028907450619152010991881522331577987690493575727928319524626424898410658215814471515749736709017945048500371439715447521717153560886329776477946468040157925929343602786502631281674005518718359951363103003812766698816108535676389363697303060151304321161017901709294597034432332835146316034278012310339057780659325912993586302220117250205497333033366854117862970821921197242146800564610731355486054883238549820451493510870168041306408628032042990042139072273755017346492666824327092607121286111195242140854703733089999975786360446426389654544217294497308535805521845940053729062332577078178770513255633285568724036960872880003403222021126473235242900105468253004818021844899735220075211488262011333536393561093677357353421369606205191438350869668727007860374073640908)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1860289489543388729520584209222584127169647004003597910706977901754339269026099474,1022704962391217736487154983094105556786834125267368405577676478184383243794273329049982054732,82973918217938467948542740818365977959153116571603404944540813911858785973642633837498815004212976190292064580019,37731153547163023049221220377202529095899380317422245817159759017514297267515593214395582314655100472008506454452,69691372300930018442830211559861,8589247504806682855256207798,8747283257500203065995919966945242275397679472971564084833163619807839816342003149328835947616433066820412941237596599,69691377136633296910143003406776,69691375925493147428529279971769,38313243082525698025324901408893797280100794,38313243082525698008399644209923057177964987,38313243082525767351176026633343068502340028,316485093675216655239056799662014542900287303636738700950439613376931848256155917018833523801423704774225854772392381,1774680563076375116232436243304627178774632984516151699490238080587505906921763226226314558488464433517331244686496213753266805256638,1774680563076375090374568623073623792741787962749867979616154528666384343724615947584634212126972707692228719070392791474186381013439,4412870776117705005070976509681135140582578065673846429666432875024291990212081357823256426799461339237085433986648495196454629824,37731447119471921281903043509278853074038673558122225171766934716382880690542739149568985505442018323312333140417,312791306084509859617437945508249945247797785387540894591253676035913097052409490946032602662365624806907282366509506,309093609858359481538077135474276265890817926198136617542403269293487781683416730544100539710527413918525605388857795,309093609858359481538077135476763064375952057509418288911171011234313321420066339203220264685223282605891005869830626,37897019305252352763076592128702354216742042112379881472265580830809072235672142454488028672750915775862508526492132308407236587270628,97861900762326449310603298195949058044730952470468660878368495449177176692820512236003633672287626066816109188567859734966913652082123264852731319393380443730431]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1107445289621864138272085866617230307373319979128866760477528719740542872858353244058456206146174012204089412128701713370220904380522454348041329444207661770804261195058259568111247068884359775443651679266314683893829814598403205887343588040557037283872870591922511384489514340304693419851967920956936402039234873939960418862412750068938981179549214706966642899123679985212458769332870610442965846399472547790490058416001544356299394022706161994884334941547943494428120281973463546362918206271041501939052484005534438215116105998832389123400546109567066961042211118995535893758655676491462894974909185357970744540535356012232469503339829311900236995203548828700490269876234947596685328753115686583693850117128102387701082760547216987267839141841879358800822249715175493245116946266094341533935363909962441861094847051698542616058027100526468972952243196725621215570925507416031798792705131722902334316480716077550868419225598109765074705206507719151370677723682696453120802211730319584231642195566988302994073208107278884700564267846105327750644221642752840317599077062331823599599777561878884480032067776369101525347784189041383255328193713726608516748774353360230287071401706670270121875507730952424489300814279604731366654520096494510613858810511120788197129559015747151112416911272794475613648846384968475855925266357803433224560560519489735148491624939863699066234501531690379673211487431961974579113027564726529101780749672938104524094441724104804115549556730041945865937673775845075763468320612797160968428163612153015068214383695382826707368884585447928328132942665083098678080607058001291132926262595073515097825656163451661829176357599258679396828142897052292170805022855017362669683491172674218357374580653738200749259034497316239627327814455336585069375992852323523572212793695680617222185667577031168472569694478564700222529023057114992002734923964079880334628876350646152899685414326099189106228163656829139554758983933161542837748930438878174228406224895601274645072800670482393291910796243087239917935726602426058466588271616363063218737087373276981035962943652203145162950587622172971644253621351788025674606817823219161715514869145172370618756515467696833406835765055832431082932318616201187865636800210424888659039253619441077148262742947847382920849595136030087152545281701244522704974298673626841750349133232467725092454761729458419299465442120182315862760204539042278003339963989199134279669431901564519434392125277803300706578062584224703906126010965519376936300840741935885958850077917359444194359960396904003770924259501834244658056329474172886977541252826028635056379484891196912772989328413403296205324006384391870368851608261812861140203504170873794412838073366188341764409795094542827043691974896196960918593387313380509506400836385000999022388929224698087131268325388819992770266347724299308971812624872392439071530550644)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2308629783948007657686391240668293463552669,127864243396848883855941850312573719979038416140097449338654513219713423209789739164532616614385235395659018916,1037271317149845271987422981921022089380550292542589348865127676325307040722477524899606953886850515631361063236266,70296009876374178520856931474358090495811670782464073425759278418681266462353203178195074966858223980343637518490257175220,2532094851959680872759927893805271170177580451415135170866223941782778753850917940024555129108102655364926098515114963638,45284876073451485238292878423327242883936939286448469672829174176086565668248982496756086632357099881399204855928436721562359,20398314841336950489989674642258432860167290953078892068278547443351947843663397961033896738032194521300865094074099114847680183079645945,1037271317134167058792178352447119993416571182595737830384485129581007117015730981801345827269184373178459813425914,20742921027253705709649329306052781426095042614844870152602746050812969483982535662601331549071759468074219403566421943366399,8302516789248033070636853178768931309964766844012183910298038894104509202620575359350374959980238991885386047715128064,557337734059560475754608952462653446744849636983594968443057242800045282287181192716829508086020513490698946870678873866089218,66682525770471857228825149615250475244678332113076161868682873688584473503247913571999089504248097484984752426289077531395,5497676998130816099178709751907511274350727214918026477494166875877787624646784099141141790898877492455625180112610243332,5497680695827042265235549921719994363136628862089197570811971601934515230452803993957460959278117544031942964509254202119,5568289090930981171983953961579451719075331754861871651240934943714923563867326995373115324406871312860268441867884016395,8304979715248758320638273788628706674862723831803954260979729112975518916354049149683469114974641092363330450052199180,680953650734989256909845852787183275823365969156813268184531336518301472217491753798836850021650181884474804903457550,3111105323556317703074867446757002201450640361075392051723638593853394887067361343269535791669177003810214615198654846018518553572113,10293784026564477037085825395766186405119192664626782003978453226979038412470706862388236345784179512903316242,20742921027253705709649329306052781426094860489636223659218522703102603162378255632716899065488834916000598229917104146068243,8248601465830003920618556147387380590779163959984248221888313563154172591756014494875783189966665430018743448713147158,45698025946097383992732325146805917076346056717199565821672772568517777454735847191570680158379033908978298103332966911554328,3066742608450384665321612819810712862195657367869378986520910920563560946142471333300896201171510770560656355823272388869254967046938,2532094851959680872759927893805271170177595274613796833400698571886321359190760715263919221687121015021635583522042393372,2532094851959680872759927893805271170177580451416239504259205264323389342727603301200472435229488138690506953114209334046,993532060070346896400029041960753378460848665562793919642729286390505555821731078989759393788738237073884719461152,690804152284087876712915612812219179274635903974429629851518409869362902660366056451690416585371410794676461901034275,570245937188548575606727905977959341112790495324690534834049194117854403235896936887333911745526324705019789120213206821876516,2532094851959680872759927893805271170177617506692942506381827046712891315450825798468670894427544199057806810823444771621,38268557723169253941496475464721734933110954867953074824703473529307553523847698624592109378054153182534192040018798589415156007154470,4671454717317448969025689211041078669337786509147562040287767193313675079722074676259614854917214194280845662690099956527820550951,169926009055262357173447305675184385442570091777572763790154655898712479156044083924003574435059059570003294405487315281107858216,169926009055262357173447305675184385442570589343657613728999173698413218612939393401058486518003589898277161942600975760016651049,679722338041351929434462132784053787884546533703850928017698429907818861105955594187846901657385927776793545062593322,575864912907257270442859982637941477341689207072176864907408136307895611379304987870356770788974034560770132568014475025822510,4764065518771225294229391094875554138415548278167060853447049068709212742945168290951163875168409746480830852058040003015768912689,1037271317145365782503067373499907204819413403986346057870658377255507062520549941157246631996088760644817849004853,4671454717458668225466682710911000472335552996091953488885461204572911075548864901673363431286672176355083871330822815150539649864,2967419107278430314271948121839390065537865,4671469095526885639168363999532227610700644393166118069835502885253219222083327819621832233012886754014210913093270972433959072593,69610099755814385022782392035293750816202442116671866941463884443492426914261949013892245904989241490135633186215088468818,4671454800191533460110527419803903542649386179272874633220808978950166141226299740447655553199359549434568548419829739393015460695,38645640122664972775161110345891975842882502524690494612812942518153436423094375305444928259176547122646366573118003243199508590474074,1676260544810931056515026775153643837512777406735627101,109478932124239123687034596447478268451062132796759971270669150,6358455235426027126184770045964235078426950834411743498229620188311225415192343378893381958587714567776485449990989263047430498412362964154027994824919247209674657870689,8664553383749368043566290184747672443383166365470943748584046382649174031244589001187688991269067156465349444606473058,122858696099357186826944914937192613459414602333006019557019313464089213170893541242464746932429148209004262243,2568159390237430618229351331990692422167460875955237084339003184915180688159033643238314612595066535867326362339969540707897016118893659403113,1344011896296258296781063657258440197182714910965085034,291121621620745518254949870534413464427,20742921027253705709649329306052781426094981906434749657374733223372255311122921698750881797099581211936268534223666214450028,1392033866180709229965181014958299261064981491608289227336644477525031973484474222925603264945204385048167291949537814148316192158577,169926009055262357173447305675184385442568102363151025187604979900940726754486620529210151524862351305798621053710469691342959476,8497327532225483433093661978022336206661358904773808702064430013595150102966950452850038684716287046634466930977780598,319674148477343299317922699098167160882180108671071427348747365473167953164310671031037738472912363334461712039372494420478107189776593790,8497327532225499111306857222651810108757322883883755553582910656141894402890657199393136945842904712776919832227591115,123739399567897374287403470160988614844680483288846639508534547578413791555311519408763634056823436472641237967,125390718571410225775763261205606117442054010081047801917625611542772376026095228470574047415062726966960567249,8497327532225452076119657779836589458743629876339565061096149779758980350569384157380173390595939197124036924505437140,1037271427273614755385700406609344140369818559227655156898376008287971156910196247085760316373835104809739731710935,4341964877126382552,4671454717317448969627283089928790317039182414637665132083338797348123624701933911623113936909889068249716358400131520241242059742,93547211823567016050057723370925050792959122977762,4671454717367886003190189803925964787505907663174381403636002738588494916627902828427987441783649120587345550534311768338167084019,313497649652642704712708716421628299648783888365767715087842367254578632516270940413407107958639624141704260730894231747429670985530455036,3005544026357473566374923560528971338462205,38268722892382582247705019825615439933853276555242584057696194548704739841472833663613671201497778636830604944912140055329001552589823]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 294620659836692598599616902832285446949242164193350975792678872065850366475832860298061602280285743328690566628619149496989473719226912684928784190371444164812869407738941584115103020770090491530963767090180334996966533124173207164031474595911404685977833721156233288657150384378566844657814288269642077909409839708011658969473335993861724089872390718950204419848167811129417802761931768437264843631285665051818883788962487140473083650801852761467908217907087307661438738346129024692433926846413008943614899296151795877722584168397550799833528202292601821006792601481280861941717515941752932485803943061551346016567969966189235115493031646962136828199739564905839047070305828889513574881715205613319121935665590779760076645728557917209301780273966932803883895873918918456111294456650081523136599238537257786217970215848567061831877543740935735490216508604644534494798773335926018180742451120355879432201874253467017456753421067576289309575999300357466261971044577350865499282007375631902517462268436273840450218692810985951274730521523855162181581829137923642248440544573779581904696371944376710632503943186710642434726312492497763769216270257439528351661902339934176690443197958289699615310267983140015896885253156806460890960122172041066996338175408782399082616409888665482285660944101749677988403260185759819602282646479818190028540591463916652417162123680343661675706906255859582691130105864327173787419445237400392500052434966286805994275397008623683466424911469009309337916138724525402284284236642662873024883884002962295253773993265196524909212882991002275909184238065416238482479265492514986637397509861638807085114094431059634027115618565101869882638607890605249552284193456923709112582641423794014475951855072336043808769450478363914857039303774448945814322413967971793493662325299493722494912021052654679297423087404576280907224904082947476286513180884059576292471880991670645847831152465198272001291577278990443017358707096615438147492287048402829165092107870805559395652182720971410024444895340679442426940910717712364760359677952290291957885919106299399431386948965350038942919128135841186488034136760297406103062950217601773371715219227075654041105267839586056917617676090491417954553667501884203259206948036476387780878353083415685888622871039869047140932867603276919274593699551628069874606773845207128520320011647692267903862113104153430180496204935114699916816029218989507560301206379902689413634008589590563285259343439219934637777123196708027715049580289814338221557749657426287538888131996520189682549882173709368479333696642264501228713891535807207958433615209042847250145661393674378919880140891777471099836229478464944493714975886389225071886230789896530936424729761410606685439305660734276101319948933402069936834967420353747024378041956659793887384067597189880316135248678288047085788627738501799916903664427911289717544765606964953264849438688088292367226575606485938959276066939733447326884061476488996299212154318384818029007915567850927265038615978325473748376153355937450609607860992421447368114115442833630316892943375146744219210598331996653211257223824836957340347812692427970217860723306786515161888902712420556379039741821720741101507238405201770065383217799032575470212548801136971135679203400144)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1037271317131926766536448606322032837224579461575390558990880335344721331333242559875250018958050009330609515771126,780530556026451876740825522146610436906995643319054238290793035192237427301936521101777361853731525006529100373565929398441518738862844162454953,1037271317131926766436291621437618825334932523967678253568301737364954577761964806261393799211286270160984233588146,570247692325058079671242053333535495397333714143624447984189907175821788098905114912182997909424283575322277678060974020605369,8497363455532829541646715775517544696360529643214076803725172352317850659636198605900789905456166340056548507455174075,8497326629944744070645700440803306530489485134551965201297501892778146035614274404154635991994000816955421284865521137,575864912907257270442859982637941477341689207027710893388843937693252824937179621614392967432355920555207526242688238419555830,85893733962508797095478897772306888277745721832965037565153159617052291058125240896046570401369315400666083423862804749095588745045171358490204497529530992064479544957149020916364765164867187984939726335]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 34555356401613642478334122447092171206639534503169065101081062014858859213665441226819807803408737671189211591200538590951275719923757775346498299008717490302228937189213659856711678487647517126885490308428932083602221992150883981212269920164233385748287232830955432404977286131898909861168366454342176070599019588724122711758332974591730745861287289717000593014493063679155820258567680694009345420093339029767619795448294200546243647417572182235520140097033805655446023175465596367153306467422319824097865774507354646927575949554290444112692878267099539391551687428188369684780928432665472763684167428468062691566698526464436754876154260553899931499838317526525938574395047769852489331172455175604996793660894860519565504529593259719545926770754006715473193976865797466959481472434550443532027371747640064769858328745380631048677152255657469540917751789788085466826008895955927458241756375086663259159655330881104083105839805550472712508367370827824272271746148696641178633159183977329560408221065599114485521869730744770066754638916475264864955240757531902390987642922193507345809660779203030858258608423120856478340222858978080616432623357091391642153771034603536029185216811967147024486181441570612779880380215396718292957203284151811440276019450525787571234321473858583476776819065951011095228884213967684871357729145681361952940791330268792433931771073166188082456326270400845833760672363128675371829722713520977416232787147220010574548486887779094078840582787009141832719779231278172852303580144379112882879691856633486198299490395617439723323192175745296793065400903701805906865837003427016615728799633683928636404809596262934691302066261299054498911822812961174462867960391301304613167733681439321190514772809473534499765381436220214936265833552206171668580260784262510245112475680733406253392977444379595397120388695386845238604321369208580892314447934221005351496253243223486787979747820964639162233797078821365431824826963103670607314546248316738833137117794901793498571407229990747159632200925419483301099623256421407411503220717015566947041451219004345022269804172265198593321404415466976856314411299498853850166535665337044158179212460174829017463549943743339348973588311696069196437399028954921106724410311861524543846894228080514830248276661705070317870117341793603786677669700792971825525576555795609493392788276043773265018126994816444486212348946967027574103678063473637395434838483094833658071934906166184471760248821217341821766228757224966698814166471842213188435680447816963935411209368582657172753673957598714513253409226146958310166942489349559811726646009466797625602630934094479813910035826382962631570569999540280283007303918887456754264482071264552398893132674195162188982743940518171282481553255467717812317859546640091007875009483717319879581220328646528981913716019336276983915666906259418278761813553628393505866)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [562238001036092976461217650420214824208993239536320644154515810528544585587043769993079425935431646164587]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 108 s19 13824 (Replay.Compact.unpack 108 13824 80628430758711800386713621177157321006515330893470468851972960776197204978843223203309840737502797983390740313189860028617675114887095322861327619795856964746382948572409314687594160128908303743653795568356109931030115523955272992604494201223577264719495962127279356516080443587215037263102695864363638544762874428052778736590317508864105584506208723051520052627092211012936117613641539556362659334278339735805689700931990505229039634637719292697246538577065258938787590950528574898682454408549408593370018099090203403821509484872335227399045376785045268058708933151163811073781585572)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265600992372157458575229518663104394278604972844830288082201216600 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 13931
  rw [show get s20 13931 = 3618503058265600992372157458575229518663104394278604972844830288082201216600 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265600992372157458575229518663104394278604972844830288082201216600)
    (b1 : f 1 = true)
    (b2 : f 2 = false)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b5 : f 5 = false)
    (b9 : f 9 = true)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b17 : f 17 = false)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b33 : f 33 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b79 : f 79 = false)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b100 : f 100 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265600992372157458575229518663104394278604972844830288082201216600 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265600992372157458575229518663104394278604972844830288082201216600 : Nat).testBit z.val → z.val=3 ∨ z.val=4 ∨ z.val=6 ∨ z.val=9 ∨ z.val=10 ∨ z.val=19 ∨ z.val=25 ∨ z.val=27 ∨ z.val=34 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=158 ∨ z.val=169 ∨ z.val=173 ∨ z.val=181 ∨ z.val=201 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b5,b9,b12,b13,b17,b20,b22,b26,b33,b49,b51,b61,b65,b77,b79,b84,b86,b90,b100,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j4.mp (eq.mp a))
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
  have b5 : plus l z d 5 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b9 : plus l z d 9 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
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
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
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
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b5 b9 b12 b13 b17 b20 b22 b26 b33 b49 b51 b61 b65 b77 b79 b84 b86 b90 b100 b112 b113 b125
