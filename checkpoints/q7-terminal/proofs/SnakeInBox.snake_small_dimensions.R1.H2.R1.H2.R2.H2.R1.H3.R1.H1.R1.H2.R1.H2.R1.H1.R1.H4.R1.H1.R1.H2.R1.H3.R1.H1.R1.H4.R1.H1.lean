import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4588025)) (.fork (leaf 4211067) (.fork (leaf 4522433) (leaf 46734412128261)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 16084282273381965851) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (leaf 442166977231) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 70927023824959) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (leaf 42548682827) (.fork (leaf 107211444477955) (leaf 139104396091565))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 7 14 5 (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 4292977) (leaf 112706183602189))) (.fork (leaf 141304358904001) (.fork (leaf 59930162339885) (leaf 56318661)))) (.fork (.fork (leaf 103915996946589) (.fork (leaf 689) (leaf 475457037097))) (.fork (leaf 4588029) (.fork (leaf 54225993848) (leaf 55794309))))) :=
  ⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43219853397) (leaf 440421933773)) (.fork (leaf 4489677) (.fork (leaf 66528440279127) (leaf 106113677893777)))) (.fork (.fork (leaf 472101184289) (.fork (leaf 38118957065) (leaf 34636831121435))) (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311))))) :=
  ⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 95119231787051) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 58384713) (.fork (leaf 4440491) (leaf 139105066770555))) (.fork (leaf 57731273482311) (.fork (leaf 130307766132963) (leaf 452503003883))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 35 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99516876496949) (leaf 601)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4506095) (leaf 467537224469)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 673) (leaf 4506029))) (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 42817151055))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (leaf 107213323526147) (.fork (leaf 4292893) (leaf 4243787)))) (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 4260137))) (.fork (leaf 132505178579145) (.fork (leaf 58384681) (leaf 51809779796))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),⟨(endC h 19 true (by decide)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56630687899719) (leaf 4588005)) (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 114912723574861)))) (.fork (.fork (leaf 57285435) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 54352341))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843418129) (.fork (leaf 476933612333) (leaf 106115288719541))) (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 52228882915343) (leaf 48453926946))) (.fork (leaf 129207851573347) (.fork (leaf 137996964618299) (leaf 58384741))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4571585)) (.fork (leaf 49796268086) (.fork (leaf 4506083) (leaf 4538769)))) (.fork (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (leaf 138003407790235) (.fork (leaf 1020129090227928585098253926428) (leaf 85216110829595))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 14 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15940131898786537499) (.fork (leaf 44964896879) (leaf 66527500754985))) (.fork (leaf 55614063) (.fork (leaf 31339772813353) (leaf 53565813)))) (.fork (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 57465681) (leaf 67626206978075))) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 16480603444543774819) (leaf 130307497500845))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 16 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 4374801) (.fork (leaf 54663675) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4243837) (leaf 51407077454))) (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 851768033450251791294590943256))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224751841) (.fork (leaf 62125695672361) (leaf 123709622509781))) (.fork (leaf 4210971) (.fork (leaf 16516610251866202171) (leaf 42686259806)))) (.fork (.fork (leaf 58203051) (.fork (leaf 457201197817) (leaf 668530540958528860065840054278))) (.fork (leaf 647) (.fork (leaf 55528894341157) (leaf 69826975162455))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 10 (by decide)),⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 575))) (.fork (leaf 464852542219) (.fork (leaf 99515801968661) (leaf 48051224604)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 4243795))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 58384725) (leaf 140204578660475))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(incC true 22 44 9 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95115071037453) (.fork (leaf 61029808365639) (leaf 50601672770))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 139103322218653)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 141304358969569))) (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56187573) (leaf 138001260109979)) (.fork (leaf 4325729) (.fork (leaf 45636067449) (leaf 443643552467)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4211071))) (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 69827109511271))))) :=
  ⟨⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 22541129293829))) (.fork (leaf 132503030833297) (.fork (leaf 4374813) (leaf 4456905)))) (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 464449839883) (leaf 129207986053219))) (.fork (leaf 448207512287) (.fork (leaf 123709085556881) (leaf 137997098901619))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 11 22 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52212482138) (leaf 56630687948871)) (.fork (leaf 437334549187) (.fork (leaf 121509793800269) (leaf 68727597867061)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4227417) (leaf 141303956250817))) (.fork (leaf 76425118900227) (.fork (leaf 18143888236565) (leaf 69826572574823))))) :=
  ⟨⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))) (.fork (leaf 132505178595533) (.fork (leaf 931005867408065628105368862776) (leaf 58399683)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 747768376060085868192602570766) (leaf 112711552868493))) (.fork (leaf 53959077) (.fork (leaf 56628540153895) (leaf 4211023))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 7 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473577759523) (leaf 101716972740661)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 56908557) (leaf 55073325)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 58384761))) (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4555201))))) :=
  ⟨⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),⟨(monoC true 23 8 (by decide)),(monoC true 13 6 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55530505150469) (.fork (leaf 4506001) (leaf 101716973494325))) (.fork (leaf 593) (.fork (leaf 138003407855771) (leaf 4432411)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 16079778123998781467) (leaf 665))) (.fork (leaf 141302345244833) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635))) (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 69826572574767) (leaf 16516663028425121947))) (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 54532587))))) :=
  ⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(monoC true 10 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615)))) (.fork (.fork (leaf 114912724033613) (.fork (leaf 4309361) (leaf 141304358772929))) (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (.fork (leaf 58186665) (leaf 4325759)))) (.fork (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 645))) (.fork (leaf 53778831) (.fork (leaf 29140078370853) (leaf 4506061))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 6 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 123705863938193) (leaf 57645927))) (.fork (leaf 40134925950981) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (leaf 99509627953173) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))) (.fork (leaf 464718308107) (.fork (leaf 46732801122309) (leaf 129208120270947))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 22 44 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54876693) (leaf 132505178546321)) (.fork (leaf 137997233119347) (.fork (leaf 48934106603603) (leaf 58384717)))) (.fork (.fork (leaf 140204578857083) (.fork (leaf 55253571) (leaf 134702322458677))) (.fork (leaf 139103322218701) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))))) :=
  ⟨⟨⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 56171187) (leaf 138001394393243))) (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 58006419)))) (.fork (.fork (leaf 4440573) (.fork (leaf 1084509830362490931464203714614) (leaf 639))) (.fork (leaf 439079592649) (.fork (leaf 4530727) (leaf 106114751766673))))) :=
  ⟨⟨⟨(monoC true 24 8 (by decide)),⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(incC true 5 11 4 (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332555767885) (leaf 136904298930377)) (.fork (leaf 136904835801289) (.fork (leaf 16480616639220310139) (leaf 45631544647683)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 448073278175))) (.fork (leaf 4276521) (.fork (leaf 114912724066449) (leaf 130304007577645))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 67627683438675))) (.fork (leaf 822024830477183337389646970892) (.fork (leaf 141304224555201) (leaf 123709622509769)))) (.fork (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 461765157637))) (.fork (leaf 124802288115811) (.fork (leaf 1188499817268446144018875940960) (leaf 931005867666333555936184696888))))) :=
  ⟨⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(incC true 15 31 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 140204578889919))) (.fork (leaf 70927023743073) (.fork (leaf 85214231765019) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 4210959) (leaf 653))) (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 52231030431771))) (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1054795642494563965795006758954))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4571537)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 911196409186092209084383756336))) (.fork (leaf 4456943) (.fork (leaf 4210991) (leaf 85218258313243))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 871577492225609516479488393296))) (.fork (leaf 671) (.fork (leaf 473980461859) (leaf 4440493)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 4473301) (leaf 69827243728959))) (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 53582199))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 6 (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 470758843163) (.fork (leaf 67626341195803) (leaf 1267728283084220674327277207680)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))) (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 139104127393965))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 463241732871) (.fork (leaf 125909315919971) (leaf 54680061))) (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 4268551)))) (.fork (.fork (leaf 4211047) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (leaf 4522389) (.fork (leaf 55433817) (leaf 24740957888517))))) :=
  ⟨⟨⟨(incC true 21 42 8 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),⟨(endC h 13 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110510650499207) (leaf 435857973953)) (.fork (leaf 121510062301261) (.fork (leaf 4391281) (leaf 57269049)))) (.fork (.fork (leaf 851768033450220264447797690392) (.fork (leaf 141304224751809) (leaf 4243739))) (.fork (leaf 16512106102483017787) (.fork (leaf 812149115899509319876720771140) (leaf 56351433))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54335955) (.fork (leaf 62128917192781) (leaf 476799378221))) (.fork (leaf 70927023808625) (.fork (leaf 136904835915977) (leaf 55827081)))) (.fork (.fork (leaf 43488321625) (.fork (leaf 440690401997) (leaf 472369652513))) (.fork (leaf 38655893521) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))))) :=
  ⟨⟨⟨(monoC true 9 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(incC true 6 13 5 (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55024167) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 58384727) (leaf 4571563)))) (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (leaf 61029808365607) (.fork (leaf 452771472107) (leaf 14844413698051))))) :=
  ⟨⟨⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 42 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 53002939) (leaf 4227441))) (.fork (leaf 467805692693) (.fork (leaf 141304358969537) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 460288582399))) (.fork (leaf 138001260044443) (.fork (leaf 681) (leaf 62128917192783))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),⟨(incC true 2 4 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 66524279119913) (.fork (leaf 53746059) (leaf 138005152948451))) (.fork (leaf 68725987057741) (.fork (leaf 4555265) (leaf 4473289))))) :=
  ⟨⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 132505178579089)))) (.fork (.fork (leaf 137997098901611) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))) (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 66528306044981))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)) (.fork (leaf 141303956119745) (.fork (leaf 136903762043081) (leaf 80823165411331)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (leaf 56498907) (.fork (leaf 124802288148579) (leaf 133))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))) (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 70926889590897)))) (.fork (.fork (leaf 85216110813211) (.fork (leaf 16084264681195659291) (leaf 136904835899593))) (.fork (leaf 55990941) (.fork (leaf 44025258081) (leaf 112711552966797))))) :=
  ⟨⟨⟨(monoC true 10 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 7 (by decide)),⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 134702322573365) (.fork (leaf 134702322065461) (leaf 466194883345)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4243813) (leaf 1193447346517305449837751713954))) (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))))) :=
  ⟨⟨⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 1228113899115955198964373520496))) (.fork (leaf 470624609051) (.fork (leaf 136904298930389) (leaf 89619526868995)))) (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706))) (.fork (leaf 139104127590573) (.fork (leaf 102814874558491) (leaf 4456929))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 4243757))) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (leaf 53188935) (.fork (leaf 53328528777233) (leaf 4334095))) (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 120406925860891))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨(monoC true 3 1 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 25 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 54628696190))) (.fork (leaf 55810695) (.fork (leaf 43354087511) (leaf 440556167885))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 7 (by decide)),⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29140078338053) (leaf 4538829)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 139104933028021) (leaf 123708011454621)))) (.fork (.fork (leaf 472235418401) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (leaf 112705109844037) (.fork (leaf 47782756376) (leaf 133606166782051))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel)),⟨(carry (missingC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 4211027))) (.fork (leaf 4506027) (.fork (leaf 4243797) (leaf 140204578791547)))) (.fork (.fork (leaf 50467438656) (.fork (leaf 128108474425541) (leaf 452637237995))) (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4972590))))) :=
  ⟨⟨⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890863261) (leaf 53328528793617)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 141304358969585)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 62129722662957) (leaf 460154348287))) (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 54155709))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571565) (.fork (leaf 846815668756404478836625522758) (leaf 4465183))) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 42951385169) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))) (.fork (leaf 132504104607917) (.fork (leaf 16476112489837125755) (leaf 56695539))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 4309289) (.fork (leaf 137997233135739) (leaf 16223858129850556443)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455))) (.fork (leaf 119311441666247) (.fork (leaf 132506789388489) (leaf 55974555))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 441898509007) (leaf 57809787))) (.fork (leaf 78624276406403) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 133605898084451) (.fork (leaf 137996964552763) (leaf 4473337))) (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 139105067032699))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),⟨(incC true 7 14 3 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 55 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 65427989127267) (.fork (leaf 50064736314) (leaf 85222151577731))) (.fork (leaf 55237185) (.fork (leaf 40266702889) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 4440477) (.fork (leaf 57072417) (leaf 66526963769429))) (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 443375084243))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 14 5 (by decide)),⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 19 6 (by decide)),⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57990033) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (leaf 66528037642341) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (leaf 438945358537) (.fork (leaf 4489713) (leaf 67626072694811))) (.fork (leaf 127008827564131) (.fork (leaf 4227369) (leaf 123709085556937))))) :=
  ⟨⟨⟨(monoC true 29 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨(incC true 5 11 3 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4325753) (leaf 4440571)) (.fork (leaf 454113813233) (.fork (leaf 42334217674757) (leaf 130306155323469)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 136903762043093) (leaf 461630923525))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 58219437) (leaf 140204578889967))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (leaf 649) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)))) (.fork (.fork (leaf 577) (.fork (leaf 141303956119769) (leaf 4563499))) (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 46734412161093))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 138005018534011)))) (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 65427854876743))) (.fork (leaf 117110136348821) (.fork (leaf 121510330736797) (leaf 4260209))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (leaf 106115557138605) (.fork (leaf 46173003905) (leaf 69823216607263)))) (.fork (.fork (leaf 443777786579) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (leaf 4268551) (.fork (leaf 66528037642313) (leaf 643))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53762445) (leaf 4440525)) (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 464584073995) (leaf 29139004465157))) (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 1158785629363652716749034913876))) (.fork (leaf 62129454243913) (.fork (leaf 135805726941411) (leaf 633)))) (.fork (.fork (leaf 437468783299) (.fork (leaf 112713163448397) (leaf 66528305913909))) (.fork (leaf 57432909) (.fork (leaf 4276569) (leaf 141303419248833))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 26 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 89619258433539) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (leaf 132507057823917) (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 54499815) (.fork (leaf 931005867666333557036501762104) (leaf 7129))) (.fork (leaf 70926889590881) (.fork (leaf 85218258296859) (leaf 16079760531812474907))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 10 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 657) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (leaf 138003542139035) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (leaf 4489665) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (leaf 95115071037483) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 7 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4588025)) (.fork (leaf 4211067) (.fork (leaf 4522433) (leaf 46734412128261)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 16084282273381965851) (leaf 56007327))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (leaf 442166977231) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 70927023824959) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (leaf 42548682827) (.fork (leaf 107211444477955) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 4292977) (leaf 112706183602189))) (.fork (leaf 141304358904001) (.fork (leaf 59930162339885) (leaf 56318661)))) (.fork (.fork (leaf 103915996946589) (.fork (leaf 689) (leaf 475457037097))) (.fork (leaf 4588029) (.fork (leaf 54225993848) (leaf 55794309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 440421933773)) (.fork (leaf 4489677) (.fork (leaf 66528440279127) (leaf 106113677893777)))) (.fork (.fork (leaf 472101184289) (.fork (leaf 38118957065) (leaf 34636831121435))) (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311))))) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 95119231787051) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 58384713) (.fork (leaf 4440491) (leaf 139105066770555))) (.fork (leaf 57731273482311) (.fork (leaf 130307766132963) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 601)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4506095) (leaf 467537224469)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 673) (leaf 4506029))) (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 42817151055))))) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (leaf 107213323526147) (.fork (leaf 4292893) (leaf 4243787)))) (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 4260137))) (.fork (leaf 132505178579145) (.fork (leaf 58384681) (leaf 51809779796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 4588005)) (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 114912723574861)))) (.fork (.fork (leaf 57285435) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 54352341))))) (.fork (.fork (.fork (leaf 62127843418129) (.fork (leaf 476933612333) (leaf 106115288719541))) (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 52228882915343) (leaf 48453926946))) (.fork (leaf 129207851573347) (.fork (leaf 137996964618299) (leaf 58384741)))))) (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 4571585)) (.fork (leaf 49796268086) (.fork (leaf 4506083) (leaf 4538769)))) (.fork (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (leaf 138003407790235) (.fork (leaf 1020129090227928585098253926428) (leaf 85216110829595))))) (.fork (.fork (.fork (leaf 15940131898786537499) (.fork (leaf 44964896879) (leaf 66527500754985))) (.fork (leaf 55614063) (.fork (leaf 31339772813353) (leaf 53565813)))) (.fork (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 57465681) (leaf 67626206978075))) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 16480603444543774819) (leaf 130307497500845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 4374801) (.fork (leaf 54663675) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4243837) (leaf 51407077454))) (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 851768033450251791294590943256))))) (.fork (.fork (.fork (leaf 141304224751841) (.fork (leaf 62125695672361) (leaf 123709622509781))) (.fork (leaf 4210971) (.fork (leaf 16516610251866202171) (leaf 42686259806)))) (.fork (.fork (leaf 58203051) (.fork (leaf 457201197817) (leaf 668530540958528860065840054278))) (.fork (leaf 647) (.fork (leaf 55528894341157) (leaf 69826975162455)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 575))) (.fork (leaf 464852542219) (.fork (leaf 99515801968661) (leaf 48051224604)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 4243795))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 58384725) (leaf 140204578660475))))) (.fork (.fork (.fork (leaf 95115071037453) (.fork (leaf 61029808365639) (leaf 50601672770))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 139103322218653)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 141304358969569))) (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56187573) (leaf 138001260109979)) (.fork (leaf 4325729) (.fork (leaf 45636067449) (leaf 443643552467)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4211071))) (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 22541129293829))) (.fork (leaf 132503030833297) (.fork (leaf 4374813) (leaf 4456905)))) (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 464449839883) (leaf 129207986053219))) (.fork (leaf 448207512287) (.fork (leaf 123709085556881) (leaf 137997098901619)))))) (.fork (.fork (.fork (.fork (leaf 52212482138) (leaf 56630687948871)) (.fork (leaf 437334549187) (.fork (leaf 121509793800269) (leaf 68727597867061)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4227417) (leaf 141303956250817))) (.fork (leaf 76425118900227) (.fork (leaf 18143888236565) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))) (.fork (leaf 132505178595533) (.fork (leaf 931005867408065628105368862776) (leaf 58399683)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 747768376060085868192602570766) (leaf 112711552868493))) (.fork (leaf 53959077) (.fork (leaf 56628540153895) (leaf 4211023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 473577759523) (leaf 101716972740661)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 56908557) (leaf 55073325)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 58384761))) (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4555201))))) (.fork (.fork (.fork (leaf 55530505150469) (.fork (leaf 4506001) (leaf 101716973494325))) (.fork (leaf 593) (.fork (leaf 138003407855771) (leaf 4432411)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 16079778123998781467) (leaf 665))) (.fork (leaf 141302345244833) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)))))) (.fork (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635))) (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 69826572574767) (leaf 16516663028425121947))) (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 54532587))))) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615)))) (.fork (.fork (leaf 114912724033613) (.fork (leaf 4309361) (leaf 141304358772929))) (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (.fork (leaf 58186665) (leaf 4325759)))) (.fork (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 645))) (.fork (leaf 53778831) (.fork (leaf 29140078370853) (leaf 4506061))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 123705863938193) (leaf 57645927))) (.fork (leaf 40134925950981) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (leaf 99509627953173) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))) (.fork (leaf 464718308107) (.fork (leaf 46732801122309) (leaf 129208120270947)))))) (.fork (.fork (.fork (.fork (leaf 54876693) (leaf 132505178546321)) (.fork (leaf 137997233119347) (.fork (leaf 48934106603603) (leaf 58384717)))) (.fork (.fork (leaf 140204578857083) (.fork (leaf 55253571) (leaf 134702322458677))) (.fork (leaf 139103322218701) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))))) (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 56171187) (leaf 138001394393243))) (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 58006419)))) (.fork (.fork (leaf 4440573) (.fork (leaf 1084509830362490931464203714614) (leaf 639))) (.fork (leaf 439079592649) (.fork (leaf 4530727) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 136904298930377)) (.fork (leaf 136904835801289) (.fork (leaf 16480616639220310139) (leaf 45631544647683)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 448073278175))) (.fork (leaf 4276521) (.fork (leaf 114912724066449) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 67627683438675))) (.fork (leaf 822024830477183337389646970892) (.fork (leaf 141304224555201) (leaf 123709622509769)))) (.fork (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 461765157637))) (.fork (leaf 124802288115811) (.fork (leaf 1188499817268446144018875940960) (leaf 931005867666333555936184696888)))))) (.fork (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 140204578889919))) (.fork (leaf 70927023743073) (.fork (leaf 85214231765019) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 4210959) (leaf 653))) (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 52231030431771))) (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1054795642494563965795006758954)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4571537)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 911196409186092209084383756336))) (.fork (leaf 4456943) (.fork (leaf 4210991) (leaf 85218258313243))))) (.fork (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 871577492225609516479488393296))) (.fork (leaf 671) (.fork (leaf 473980461859) (leaf 4440493)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 4473301) (leaf 69827243728959))) (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 53582199)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 470758843163) (.fork (leaf 67626341195803) (leaf 1267728283084220674327277207680)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))) (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 463241732871) (.fork (leaf 125909315919971) (leaf 54680061))) (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 4268551)))) (.fork (.fork (leaf 4211047) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (leaf 4522389) (.fork (leaf 55433817) (leaf 24740957888517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 435857973953)) (.fork (leaf 121510062301261) (.fork (leaf 4391281) (leaf 57269049)))) (.fork (.fork (leaf 851768033450220264447797690392) (.fork (leaf 141304224751809) (leaf 4243739))) (.fork (leaf 16512106102483017787) (.fork (leaf 812149115899509319876720771140) (leaf 56351433))))) (.fork (.fork (.fork (leaf 54335955) (.fork (leaf 62128917192781) (leaf 476799378221))) (.fork (leaf 70927023808625) (.fork (leaf 136904835915977) (leaf 55827081)))) (.fork (.fork (leaf 43488321625) (.fork (leaf 440690401997) (leaf 472369652513))) (.fork (leaf 38655893521) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)))))) (.fork (.fork (.fork (.fork (leaf 55024167) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 58384727) (leaf 4571563)))) (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (leaf 61029808365607) (.fork (leaf 452771472107) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 53002939) (leaf 4227441))) (.fork (leaf 467805692693) (.fork (leaf 141304358969537) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 460288582399))) (.fork (leaf 138001260044443) (.fork (leaf 681) (leaf 62128917192783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 66524279119913) (.fork (leaf 53746059) (leaf 138005152948451))) (.fork (leaf 68725987057741) (.fork (leaf 4555265) (leaf 4473289))))) (.fork (.fork (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 132505178579089)))) (.fork (.fork (leaf 137997098901611) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))) (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)) (.fork (leaf 141303956119745) (.fork (leaf 136903762043081) (leaf 80823165411331)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (leaf 56498907) (.fork (leaf 124802288148579) (leaf 133))))) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))) (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 70926889590897)))) (.fork (.fork (leaf 85216110813211) (.fork (leaf 16084264681195659291) (leaf 136904835899593))) (.fork (leaf 55990941) (.fork (leaf 44025258081) (leaf 112711552966797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 134702322573365) (.fork (leaf 134702322065461) (leaf 466194883345)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4243813) (leaf 1193447346517305449837751713954))) (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))))) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 1228113899115955198964373520496))) (.fork (leaf 470624609051) (.fork (leaf 136904298930389) (leaf 89619526868995)))) (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706))) (.fork (leaf 139104127590573) (.fork (leaf 102814874558491) (leaf 4456929)))))) (.fork (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 4243757))) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (leaf 53188935) (.fork (leaf 53328528777233) (leaf 4334095))) (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 120406925860891))))) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 54628696190))) (.fork (leaf 55810695) (.fork (leaf 43354087511) (leaf 440556167885))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 4538829)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 139104933028021) (leaf 123708011454621)))) (.fork (.fork (leaf 472235418401) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (leaf 112705109844037) (.fork (leaf 47782756376) (leaf 133606166782051))))) (.fork (.fork (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 4211027))) (.fork (leaf 4506027) (.fork (leaf 4243797) (leaf 140204578791547)))) (.fork (.fork (leaf 50467438656) (.fork (leaf 128108474425541) (leaf 452637237995))) (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4972590)))))) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 53328528793617)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 141304358969585)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 62129722662957) (leaf 460154348287))) (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 54155709))))) (.fork (.fork (.fork (leaf 4571565) (.fork (leaf 846815668756404478836625522758) (leaf 4465183))) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 42951385169) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))) (.fork (leaf 132504104607917) (.fork (leaf 16476112489837125755) (leaf 56695539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 4309289) (.fork (leaf 137997233135739) (leaf 16223858129850556443)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455))) (.fork (leaf 119311441666247) (.fork (leaf 132506789388489) (leaf 55974555))))) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 441898509007) (leaf 57809787))) (.fork (leaf 78624276406403) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 133605898084451) (.fork (leaf 137996964552763) (leaf 4473337))) (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 139105067032699)))))) (.fork (.fork (.fork (.fork (leaf 65427989127267) (.fork (leaf 50064736314) (leaf 85222151577731))) (.fork (leaf 55237185) (.fork (leaf 40266702889) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 4440477) (.fork (leaf 57072417) (leaf 66526963769429))) (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 443375084243))))) (.fork (.fork (.fork (leaf 57990033) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (leaf 66528037642341) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (leaf 438945358537) (.fork (leaf 4489713) (leaf 67626072694811))) (.fork (leaf 127008827564131) (.fork (leaf 4227369) (leaf 123709085556937)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4440571)) (.fork (leaf 454113813233) (.fork (leaf 42334217674757) (leaf 130306155323469)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 136903762043093) (leaf 461630923525))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 58219437) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (leaf 649) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)))) (.fork (.fork (leaf 577) (.fork (leaf 141303956119769) (leaf 4563499))) (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 138005018534011)))) (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 65427854876743))) (.fork (leaf 117110136348821) (.fork (leaf 121510330736797) (leaf 4260209))))) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (leaf 106115557138605) (.fork (leaf 46173003905) (leaf 69823216607263)))) (.fork (.fork (leaf 443777786579) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (leaf 4268551) (.fork (leaf 66528037642313) (leaf 643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53762445) (leaf 4440525)) (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 464584073995) (leaf 29139004465157))) (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 1158785629363652716749034913876))) (.fork (leaf 62129454243913) (.fork (leaf 135805726941411) (leaf 633)))) (.fork (.fork (leaf 437468783299) (.fork (leaf 112713163448397) (leaf 66528305913909))) (.fork (leaf 57432909) (.fork (leaf 4276569) (leaf 141303419248833)))))) (.fork (.fork (.fork (.fork (leaf 89619258433539) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (leaf 132507057823917) (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 54499815) (.fork (leaf 931005867666333557036501762104) (leaf 7129))) (.fork (leaf 70926889590881) (.fork (leaf 85218258296859) (leaf 16079760531812474907))))) (.fork (.fork (.fork (leaf 657) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (leaf 138003542139035) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (leaf 4489665) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (leaf 95115071037483) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,868114404279976009485094939,127596536662731886639,3961659608259595000986059673649,127596536630518583352,116292382422731106390073,8451416384296620163979120700,8451416384296690532723298390,559878120757257931113495510918467702,126803903128046243968,122368679916897112200,4001278522268382470115626193033,36775956618,38386765963,38923702412,43219193997,44830003342,45366939791,49125494928,53957922961,54494859410,55568732307,56105668756,56642605205,57179541654,57716478103,58253414552,59327287449,60401160346,62548906139,64159715484,64696651933,66307461278,66844397727,68992143520,170744811681,7906480082940103114029633698,7933077041267435314578821283,7959673704446862335775183012,1895449268389,1901354979494,1907260625063,69233787912823995730329813979322,127989809984170758332,70363060031578063471875343061190,15624128417435861,15575371702440150,1038482444534174224814297,8451416384314775299976958207,303476245283290184458277157,65443329056519850101964758159661,1761687081262,120540664112,170726461745,150605435186,148996395315,146312433972,149531693365,121467850038112489782,4375833734931270198132414435167456825657,118260847290719539515,103009051139467647226172,121467608145554379074,121503834853592469828,244597424051107799771622916636940865874,252573684006177816238196290913606439270,4646865466015383120349840965525550502272,148461097414,3383846880255720782314070169875460212913117544234700367061110870872547,1840079802852,959924146214113622600290790,991109097824138958049772,3644632100508856551023087981037,89162127092199144606650601701643293897115918668272,8482855539588811134073934323,15324652449206772,1797660381687,1803565961720,15320253865824761,1031704150026294503215612,69236481321630906087779769586175]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 25836095432614676726777284152278138742012486564322885984461064597852435603207749508392560409632999634926029771483032909104361250517307622123436433017791001995866108873603035691384350995067307478184826663196071905960138501563010554399804802229110632772736669048907783014724175964121600564214998252185792490102965312241120003382725591912310224443619494983961485854089161986339647446451002946689117621196505089460961285094979999310179465431197525175506705211385516594961564592671841117603229499256855178459247678099982406253711760582152260605719231338447940311548786822389040723449519031731183884600382209241817177934922986451411312943292927925622993454887237647006626819480417610621457737954182411084316113027310726410755021016294136747386287607118897037734009365548989865804332282462135729441154627716329580265821516708606383365225816015841773300919361441005998089800276633338408923128901622928034212037764428731220874493802871670938007683017890342041048339283508708445868828523650699775351938788297902611043101012905604878590095977563608662552471532181387033835949840005502624577232804060492952985938680234237101096396958924785506414790695902747102656033967203960280008697034042571802164182346761185156634026187997249257484011953248615362469903311583026811598043884748467295679769868198096323554572614989724800341462697721855042575063609698138182201267287338623455346251810374374990318713981096944083677267277124864960530456224188023323495406728159363812512846091303409176290487002313436424722918194138819571176736157483325239375812504676024895188702250026875657096342521771276516907383051839762736492625352376741230019562174771142053215371894780110808828220370326570548627362648695719435700596936073876730580415982766964485647880397370811090884551326641107968495331379638012344127435983628246405441655935402318599770561587341336465448022078701375241983889967933466290646285259977796360034496561176602115354220364354909873588385114598555758020197000633499664949459549545965768124841561470171168463604561893386704138581166855119646187810421334070141221239824170633836618486574928459695482784286165127871295888899976110978346256052261099023816785610183336661776754550528763256832777921400453212306840496461876373187726295301110142399812494933427636488369901954342158975608628535271085319010481360890135462171835303145399908686171268995454347173044253447286776816959403148485410282114633652244324421492719042213215552268376815783604735231589222097933430742737045233130009772951734256536315486480765613079654768647185640874344231685409860180148407155067124444058967777292270359105735558717394650477399024798131428135756074998669667497177859179926997528416178659480143535885934615324073915982653921184387026804475805508532249678192725088511674548693681205146883780572687217243602464273832545140282180254252673337474774126507133699368416173368895055663779418007770440932490438509617126029901850869829283405945978522346744094249856208541877245143549012725117413833019628987572857670513347801181507017102113698160625034633056096348774963147124149428741590795633148327143877962179956688907456213693240055724939734092622747119301362838014922442)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [148997968393,1846523040269,121503641340619854352,1834710438417,15223485031092765,1786386158110,337644682622688423273093138116352283168,121467801659600867873,15421421283807779,123125328636371276329,15131114779873834,119089606531404501549,126764729727234609710,4721985020816235739213540194724495856184,3268289863133344097525284803129,730416145139295392617681729139864373028979547398476346,70581075010332554258768285504062,147386045003,123954087878666981968,15025548778312274,5070913132336882697309108834910,122296565148254540389,127161046494980149863,1051739115552189626389096,8398524109233535368553402985,126372767029025149547,8371927150906203168004215404,27585295333006009325259093646643822,128386126751916298891,8451413137669663191098036878,125911339664,38944454999495923014058473184826007,1041729071504341245629082,121503834854666343068,126764681347112178333,124314230557874655902,8451413137669733559842214560,121936281575574475426,150607008419,127161042247548441252,3367337155829698736964179202725,90989004122520579011160741663113041916900956967592,20402606774,1870148244151,41945271053836209382297112546185913,70581075010332608579074835452607,225985960004830868458990729612585734848,15623750214062787,69235813991036703948119510979279,4736615763168766612058005986942802563794,536111811079938383627946955227894485,133427139286,14730843690865367,69235815202176403069772645077721,147387618024,15623756119839466,121900248380509000427,4446932103659464068746516370157,46710264558,148457951983,1038482426519775446143743,297762730957926503398663511738679300864,244597423575720690355786573903255999234,24015571421208787734643801228251912,36997412994932236559293698757726988,1798197318413,1785849221902,122296560900822831887,4646336825053666954309271387596708221731,1845984662328,1038482372476579113145145,1845986104123,1857798705980,140938351424,42269611266746657269405941041075010,730416145139295398599856786899428540779917382645846856,117432079554097222473,1031694024579704590013260,188762951406608727174109169737261257549,133425566542,30506536735829361033118341839622993,36843219267795362675362925625846765180785504,244597423595527730689330853911855600481,4391787067029118456021074385138985571176,30506011840789485154589468643824491,64987088914678026340640730747759,8451637450077511537241461619,14836409692427124,4991683760158820886944415486839,128386078372599272317,67037232481264139153659410846612,66819355034349912225277164983189,4510083409716297937651221604931727365014,4583190949484468310660930993247146316699,90882393282210931713738317681361958626345085469178243219780066691093407,15276268031677346,93025709042247911852785897329018075671509904937365082066430128151434150,91219392615548818986543207318187760416376216261054863710196186264736680,546815327858062118234098075271533491,8345251977951424170941322171,8318655609919902329097786300,8292059241888380487254250429,8238866505825336803567178687,14735224557114306,954805905487078560469956,1377623211850386526378156541195948244702155,283144549279841255679351079270186554316,9833197860365142662722582444608522269206364668666198791125,91502472055555396429015659028363410131838739790896676386845449726825432,4338039321449963725856814863321,3961699507091521129016755229660,123918058931033347038,4912455596463784758257938600927,303472702211391326654403556,303467979844908465599124457,69235813991036703948121926898666,8451637449356935600889205739,38682441475266792854423040459743572257477612,2931588308253025844315112641518,29857420400348812579478538015904751,30506536735829361033118351235912688,32778473654423031971094801163097073,37970849813664483375029323816408050,29857420399141067405525622757692403,24015403004543931401038843736167412,297767842154857184562459473043582358517,4516285764802221305012859180022,321692972949234104031969997296585806839,3307908780684086572792720856056,3307908780684086572792722691065,253902912001965149962775360427838608378,2693854246634682870958395888635,236621000826574076888484617188686304252,3644650234838908665829292250109,3248480404358026903089244673022,3486193907448908483640414966783]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1884992108406843407214826613679491227075326907238085138826684014743980732456705428714235190322330046077516298080150272416205107542020224501901262669382210885152426461471788930978811458347827933125711802021067862849419332063414045660997483161363139739331646009170498220082266171135059312784893313848377735703675505833760741441212501211935774679845457033313344329623854942357694946140883728105430361982178241803566925958636214052696250540551493360416195321910059333168545519677444335767354777660420252009564208009279511335573388825039259964766673383316796460746610102631113149645596644408038642225909875884908254160561421526789049670809102552974240031264556836376098515239528056221336151394244512277602015094221179297041248991219076240171498893895690246432164540921507519381767585894879089016641673799928730958708538403529346511094307619417869354193666093266317029299687221690912943738684609667578148416450536546880785449975882995083622911890677527444473554870906732632486612718723987950954722383131306671155033944553043605338256411290472886027964236761652061327472320488930052454549007494556586212603338416803686526259845032901608952013628940406085192153013822423368011275410101313542314861151681628999978551023145097070037262130765534203554719037951477340739424943979018809718590330192600372669630610578799583069154399522104331585203386318832902358737669417043694265086747757311814360512468570466837062412811521507173247454477177591629676213513139246404373171676253849120155482162708386328804484645911958844738777787271428701466587633082993824889412319993071993197899284285223541164102335059019839939230191577784760621503711366579797411041219229462435182303507714213518762132592332580611022942296536925228227561394563544983659877375954641431227608841393097660027508574028592532176553967454097332853684399855788757778577342866711152078597235022131424373679862111082864987482857590577345336442662278799918386530308886252845490174485023940780542779798075338716619151458917975657638967007038919498100558965348262798636301854312904582097900935991660454329741301887878837394445281574755768883648746501051830147466660770650255106547877525622418061915290703561242909467140524936086579125287246093502900960515690180348553179296819724193396728086013668714840524182770970734642418886194356047258035020727053769839506653046420817509534232608930703192725384490317372894131738635993624944879244265300783944566958415690103096429491536534377830014378800882245780591724691175504108308184020847387247838102825928187895993314263485631482527186866905505746320029816585816814766419246917441666921679857185898562492105311665001674026669167606971009996537037765369216653588955818190946095959978256534713635401605952270616988786468576830738670183756932509947379742879728029341463176241508335026084358684037307506134070828076549983415708981577937084131563232938366891657355732973274269288182002496604623671252847243324943118253729983570791968473873975340801160845713444151642384512598713630517715860459772977555426418074016041720641077537392898157021903339363597882664885460174176839602557990319261261755911511311211453241767936834465706015544848798932831305792071834184295219415433357076822342523543346968752634696376770179704808674774235310914442754175540145532663989359655718931322576636938994749653686136692009228111077444851594280911294534551250734069979305235466171904272914486705264477776685672986790689691249921152747458223500183081313813222037400182030001480361320895843564937390910888308600921670670873114182722)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3644650234838872628229737812992,3644650234838908665822849799169,3307908780684086572791647114242,3723869935610413541557664486403,3486193907448908483642564023300,4991683760158784831759117456389,4991683760158820886948710454278,4516285765982939033116906624008,4753999269073784576075503768585,3406956072347351475513652417548,3961659608259595000986596676621,4753999269073820613670764811279,4912455596463820795857493038096,4912455596463820787054957564945,4912455596463820795857494086674,3367337155829644687171580990483,3387146614605051960202073674772,4753961791930654664802059719702,29856945013239396743135804331037719,11107018054345552226680508951688139331301643290,8451637450077511537240413214,1810011362336,1810548298785,1834173502498,1894310384676,44785719597174923942692205560665125,44785977091124784314196519618745382,348270310900798631922566016970902606888,350936555694264008684753275828303762474,44217990394058842542234905365320748,44218168734806821381909232891008046,64987084078974747873327938901043,118260847289645667381,139865723958,139865789495,139865986104,139866051641,346284257709014385277914688663370732603,42269433000960491897992718200411197,42269789607494636109080268566762559,138791064640,138790016066,138792113219,41944914447302065171209562179834949,343623854507069263137482427995545343047,343625801717446971383782336996761867337,150606681162,45515886342906384077954306606961740,144158790735,144159577168,356910292873400585096440762862724846674,148459918419,148461032532,44867027501375695995801217406473302,44867086978116139380684467528078424,148998493273,140939924570,142012093531,142014452828,125539552712201344095,126332283006326477920,69235813992955435547764557419619,304718471401318169707123377608368407780176008293,558093268712135992523297119877665895,127989809983096886376,8615846824533484254498002025,123125280256248845420,2480176932285131734842653132977155543620942896927855,36843219267795729181776880734129774940722291,554523564621892117937061686239761525,554523564621893003380777224298435703,37202557447264359055945085551459665806038138,124710789224084608125,125539504332078912639,4586521565243464228630873813984763253890,125539552713275217028,4601143073207005451210001295472451392647,4586521565253371375722615702271308928138,127989761602974454925,4362538939895184885602001949324589765778,119053577583770801303,119089610778836276377,120710959421247788186,7991968198422224904444122269,120674974607915553951,120711007802981029025,3049092192575986951805936803254530428998825,2967424424514961720574726897470906058249388,2989202495997901782236382872346539223782575,3010980567480841843898038847222172389315762,366884128112706469727761943774568813748,27422946894268903300566948704785590,40080557174451183692190109838808248,297767842154864438560189097180766672057,26773998937976510772478590708946106,21905774882800077508576728058008764,3005520094411442905564027346306787143685310,3005544026357473576047363135114132470994112,3049100169323353699370675084865398802060482,2967408469316297797656129390274429104002247,2967429076082324593615180072895991424292042,2967432401262328468139465179081774431311053,2836744687442572381413774947629590805648592,730414683503842707470013374334550686873569741094622421,730416145139295399929084812394907570286338637953078487,659893331653958006471979160826178525357322985371863069931754394844,2447661063330048512720323292452462393123468067575006,69909253375505328485190044751074,8533844406189608695457748196,20455315400411339276779907764991913097481377707787916527,8207183557138646914501285106,1807661689774316348168214275873845123880184,294816733641491241712780483535047406038317896953,294816711861425916779041456481378074230758937852,1051738321682768973370628,4601143073207005451210001302069521159436,4601143073197098295116248308012542858509,69909257002875334939249959605519,8615847119681389467405227280,29856974733472189069246165476152594,317876058045839865010221306329915910777189340435,93281828535585842930835233972344762162909457838394470193419840376640791,565232676908339335781865885956937011,36711272118320581808864394763649886676161851,294727530660697443936843255392368363638593000773,19784816082871082288659580152102917457211040490095482182,294816869754438253645445808065645000018681238857,1051739150345117590459723,8534839054684247048303482192,1051739150345100408493394,547040583436076360967137283765540184,20586999988186811109953939540583204061209001897178010969,1017796322570415817121887926671541647163846713623549274,572681550304903623136531133438465380,68297809619693227273477345739917149872511682560794400573724013,70580908382810644895949970019696,559878120758468183801602772959040886,49976367809808070969136197477335489935779616378064911749229311065808564924492911993,294816733641491566429409398266485777799657395581,559878120776602071095822210579633534,8425041082045989695397926271,3010980567156293577258751758876491555902849,8424816769656296485252339074,8478009210553350222332925317,1038482426519775445095816,112692685562221422453917425194896618833640752834509375247127949,22068053988433535958433386604139918,4482691348861447499631096559309519951250,90329714375533534440302066682760842990305188645267210789660929739036055,1041729107541934894618008,38803181887768465766458921779716252922156442,534546619115390933992235931892716958,1048517509358860717888927,69909257002875335211928843457953,2415424210763712664900197061250953437433021163738531,8507248038050211569595913639,65252272841234244872074148287913,8507248038050141200851735979,38803245693227757678420338630653637400630701,29856826167367962137818616701556142,37402942344762236603158800780400047,27585225986601521151303505958016432,764472541114124053433847400454725439022469367076338778034866621829273982388,69909260629505039838295317288375,8533844848983537250785596857,266530984253911661549220007126994261434,317876188716927786628864215040127484164979463614,38803245692984348953716414922621553858745794,2967432401262328474184094277154920304842179,2967432401262328474184832146917868686906820,570911811031785120832488057880516039,570911811031784087796805531636143562,11419293827322253826093745420911149172354454988,4446990141692481774895867893197,70581019604872646303198287336911,29856964820279730161315023364265425,343615903852027070285589522295644034515,6060115265792191829460941916840177817661879248121445675634000987741528845817301,2836760638908837119493196089317222885529048,24665990914442893041162545829457291687306368473,5546280894216463989604055258586,36707063115519100006278214761545669833496028,64551319513739737081937863480797,40242836246230733993472114470327777,362234994718233369408034506071582578147,300738741192617592180324663967494117289548158438,20179921358688810096661444559119921171994501206994163179,2463368236023018043633056582368520619136712381142512,36707044506083740391651230061104759637644786,2480176932100016133152280016235449689840761633347059,70580908382810644902549455967738,32453885830527166342785341260568059,362231911494812392124038972763471189502,578199039156478248738738522048009727]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 12982455179384833949737287318708096278785856829289137156110941832312222593914304042851707790997904060162095926810328590474181590781713076013164183208636477408188231627540287912555419572399145175252218114320737014592611086083358986750332847923412491787955997639411883402156275265905667649851512723117599429334685055088061969212271096048407514466240792681765366425331477035349665884298660463200714509170837139444498008971492219330586053255375631779247965202322477579592673460892115211093762406940020184354958151374287043185406852178999278814375843089209494086807119774053194263667964458684721844308812759092932995962588486213950823444368738865429085644271896337610785612378696090510781429486896973103467350841218818210308703330080118655658937378988478129484660664626866621804308094498615051487869613817841554337759442973268869249105830280212024805549927219566453150741194100364528034161015935875901188121303258997456092544751367568023235661498877321333150882634122511094003414018138125516157651934959143286712399313148331875017565658102196443826306143703619653723510169572467991594373566907720478327665348343000624131542039758666262969626113626240494674580077303193400209543985682074438053772959966397919052563840668379834934176559575555337461137032587436886432016874641877030489164631465744198272607721416894920267513346934457123094026177867038683287522388680518724625848229717233345896701045072997064640881823323472134408892591603300594935334236382909906335500723795097082820424104649473781341167360749477460759625273152118580761458865207172156844624565046220287528364311243374248388908085970273002145514321093285045758918835521019785197598965949147352047379178521738057907472118865909783132090091718691025273922862361193495935941674454871712749166827037454636093984854946042707410934547820887642313908982497177137443791051424423689648692956686732379787025747662854373834518396861514128805691758630929696723175258017857383585884996896962257501138253983601384218639363643738377209395121138977918710579912801857271625445329076246942764185946755388473763027658026779016086024402840885689512250601125729524433265262407255615069901848559315465182829523609385403799061995777372765529914797370807130128497981668614273539657448294449753053282847589420852596688230140853446979285790377211746052453736157430767888577084305660813318324639533529342508865248417238638762700450662004924022522806746467738577582946277396513526433362219521975550268109469778948471043458858613321986194285822010149096021262671860379302009177117577491234259837243584651150388349351019345576058072854847678261199950177717519303304067094812375637988315428640490787364886865032148375218674873754696674121762269627464521898565078763175063926555673747865673062672479901781928234932438927155463826195037170075074080330920551324657797193670848004063057215119042149353185924914516393974907146376859114399139186772665546891964226783829123475475149019631339510023864825243988019977566964389011918993556707890081227669601844072913076165194644009158152410724377106253602056761815299928621162233771016085409107873542884632615225533100181796531908245931386105162434990544887924474741047848623784653251514537857922256336456571838536224759290139568387048524809573718802332376479116393221669976666586269691958024938399915532958461280747439965339822660073603770807421787334377334733928582758276084972845097490516396674145419004961618053772807379098490769643486264574373450720999500771881653573272040089264484834031064273248104612508245549007118953826701200668172252286048874202476707351718385344416341522859491256901838767866715071030615677795299037338018979699906402870754113516181122139553402118)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [8615833542823565050775148042,8451637450077722649916708381,346271763368283752593004540962091111967,24309206231140994860516101056755233255442978336,21128776455212704678148909593861314314544739547270780453,8533844848983805534307718709,302790409756199321492485613540769455541523158590,1860304876242477933442474120970384705082980071804731204418248390988079830870169153,29856974723800339592255804840253026,108521983175888527780799955681024163878832344405606,9278160920829299200997259317290246734321030762,2967430406040942752696154964602677319800427,8507037007568299095548761708,99837181208149500249581728456167318013463128884247032564717165,1017796322570415815792254203466390226587223114773534318,578199712603116866558250497722914415,559496259104379216968107783702598391544591168555710265973696206448,2967419105087613117273942953059006972073585,169727697494862466806919776173929109353909169827260013844084,578198365717096877491844785788262005,8615837084598515163938788982,554506273035526762797588609878529656,49983657283675838880373373811441101767972250783447189385158371314025407831842330238,367550121552175152984178522314863154816,2510084923373220425679951425082609582052993,94225426668936237932272411715735303750939764700544751817183437854447235,94845505442280702647549753062736755256433419022263184984248820890179206,559878120757253355600389289494288019,11026576461857037093911034646034681714373314269422156054413076174494,10842279951437062017189678097588258457815247852471195109718031963823,11538328379183932173021230061810017721422945123634199391914493580988,4601143073355558255924246935057416066750,570896480361783624690214555511232193,1372886670303879217459770240758213183733984277084699338043659972,5467052735244370857320381159109,297767274564311812705121484557294507721,244591987919657471765626490882205587147,96058703042303854554314384578069727715683417198306033136151959858943699,2504645057800341886315318076258040196667094,32453915510862602248077800548439843,69909257002873137182631265867579,1929983736279489906635771200504656866182329142691077762915594061559195225843241364958946290450078734155,29856964829951874786206165306414925,29856974723800339790471362243762112,235593717807554920132461294247675583380151408841839899680118681418073791388746116437747415939913685,3367343201196612512266693285847,37731153533728656091813899410660918341114629259311945063447293652555297777406284851079207800175590192817828370409,93547300988429537395477800245157857901844151506924,223578790737462812392523747452053832123740331320442162435583922057239560723204468115547126983923703,2521466896135075062695689343867439253848588708321272,37572784662555618311133316433444025744070649,22828219788528559020793907262935569831842974832310396378916616942619408430166412269567]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 149510929270678938694812258071184565996323947482355877339728062053616313340744886452949976189979497343462895070829410163731938758192168310004258780821139293356982337967408057423120443021402230291826813125037335618978936935093968141725151518286658518891878104556911408158649180734428436614384437354376249661269749053829790443970313109438481936349213338969982358132902254998402763639376850065558238456398425647836833404428799442207553251056057177599569049271996487048516429514273634120401465423793875377989491762487448190192820979813372071526694545340315656478647721253531738109318637996670160084815993217808586237961195305530946637687204953228245921987966199025809357063189922059078770272038831612196296890044266864497046060733052810582707095050685199708339584784682829997244376347366160240032205974332334132835706555102805877307584471669054630506862426317085667713461848856994584596805181952040417452770154558767224027648200113827622733352427220564303414705622892587397166406228201898477552095101260425647050743091427291805599062441802538383169667100616748851600208684061580417764415993377893784646732652109788980438542230940237955288709967580817968943500736358273879832750896197662658636310017832240411493299005881194366374258677397955141522650759499897441434668649838952308536842914803323236495644087406041819291524728545229444768973920457653223284987696835226541074273349166093710559288860648205234903888074182747454279815202983806454885354772739194387200648796898919850940670414734846468263915006812350661240233145900208229936345001817816723090976643925881400745513532797918504919130976751188892424038441329151216540350931985473106235914234976918574065155113498547969228652005882713254738396567562991652221896840325973129730838609551383364634722250838369510960399663413277124617431610928630381608355956935525219638760464110327629045896202077274147315654129030106696261111457620392653781931052572886639383255281723777166862929683749404826515106494005919211041571551709293919492202524016879152247892139696329056100957987913639066395933031704856658797150370719505731731893523946431160059071516136171172116700704073775957698275554544469275447128874453967888097428448493552561269888515826269152599913741725908762605471638144791388404034721943376651588837511279275818992811758261895328848399783575306675128886296122464180481503716644904967842427474924220235694109943490353826441746004160503652020305425891436478508894482576472560457659508974946647664930222370377329630131360422092096233833350370492047145665336868252447537123047590757570634779484281157770656675533368887683295687740768574240062107573479005110481109631093472539942472234259020335447042012140502286875621310788622578618880717564029999362390660581088323738735569850779540466272496230553041475668126424859485929606993870163397448718593655215662738624736478222014409766705327544791605237383006615901611281087917606524142299507370954030948418675969183770599052986321178670680698123405933010643552357121468017746406634127740145566470390418447628586485700820570169784588283776685481123613326174867878)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [40242836246231619887547615265855788,367550365178822037176870511019734178093,24309140885626566414948164072607541318466509102,15603919843753883307112562222089953884058176661347145662911967569825441911632379877687,432660391256941176494680508089378543169121550054181439998112297165481587511847154719034,779403795321929218406076773707989885455065238329821745304953850765470964027,730042505424989891873982093338084596181911996718199853648936811531973269820,1047463881906986055880298204115003397487536157534488395931652620062197898403463245902901128804668151043467744745789,45037000260215130383609215142236215955218393896124183744503510040415876846597038950873663996918212820364539363831648937417022,5568285393234388012552384281049141464720218603157410377711112488877026469392645637462466766679142924916426427046389979455,5659067615510880892657475189439872350927122322436562766834065356880408612354175210711165236130397770552844897936056883520,96058703042302358829685936526307784122294083715125074978588141407017281,776974380604567930838257327560158434130687584702375468292906090933986105666,8497326629963096540156730726822047554239075410825608571567144798976061070286369724423042542181983593390333659594201411,1037271317131926493163401320961490394866921021724414268398108742859941256175651843242146427306530960031866045962567,87876359228822139654998749685126133706573752089495862250243063256553801,8664553383749383722326431609763141949522426907394369363909448300133084787095039562620407269519261920409130054149314890,20718713071497658477798535931590579575015036114851436877,20850411907040820801563706379236309270482271508164090190,8497326780691825583024230469885196793492229159975859661356102227002039074201430429947124843247485090605308490213857628,35992595757355279197165471778961211963578718,1038482426398829167843679,4391782118101368124384924857611285797217,6060115265792201703291754866205925885247955638395056873311772025638002119252322,362235157135993127840170233060392802659,69691383182590831029883487754596,297767842471780715394705284837880633701,29856974733472189069246165207652710,29856964820279730161315023095765351,32453885830527166577005508574845288,20771574463036098655009667813742953,2472506591164674526294786343505337370932452396210539,126764632968600557932,27423036036832064224478404014086511,26773998929514030035176186486004080,2967429076082324593615475382930757362555250,3010985219048204716938787332682023693621619,29856964820279730287415812662139253,80553385211664795711911521978771629424676099982355438952159607,1017796328190263517450811250754072688138334700111501689,1354653332502007322667565233466455500536250322265565809638218109,528804409456555926625603736955885950,1037271317140886292351134331433191803677529967944912857825583928948456351725171768129041071881510515342485655492998,4778957787636132016921345912538072904139555751061676671899367556153498604120665465426403641965230580989326827881974578634515650952,40242836246231324739649037546199433,4912451969686253803995791792523,8533844848983805534306933133,96058703042302358829685936526307784122294083684900896470554284304472462,6446390659661771243301572092989907753467686464249027301447854292970392959162769,779495256955807067967471035936067322195141706887119836987798213533378910615,96058703043910988758002605687385559676444055040403739328542392195324316,96058703042302358829685936526307784122618641892536165394457127597218209,4362538615297403064660938753388801268130,6446390438778951251466992369924995216644225479763483977915356985411118200625577,308777484752366908594428822798686477779825957290,6446390770103232271253457921293777086071517186760005157751602413963526491183532,786912908842020226398016539799049555302822722413275523143902012664514189742,6364974125831742308790023629700289311490589515365359961938175974173698278136239,49983615670893769219865643465621358522993094822040178712317509352832673454634408369,570245937191012102962794749159240017405792931115285967503071479742601365702523632008523421805298976322588999777899431126473140,414883952604951657562465410112505274353869864992726609833855688570030668563479376533953,1057835045952515577555342073112916026953143583811145346587504672412689123152678749849209615191860948703443779951070,11527438162146241883477614297156773968652716248987135546841511681655523763518177437335637828489187112610040543001830771542635300372406215177065534793474742762,791474924505487093836975017627865196518511571948745993175718529516135618949204355159792124009544872883774400611120911469506914375268310493771700489247347513017604607]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3258043947602866922526874171693708156109536054003301490703366804000427871724855097476408443172453678419389836482064330238255363389362139410216939512704567627790582915168349515574180020376701516153975184582979239123420226026904102841265552935706301709526473048584355791831912127610059674099895269713260983953742736368056599719274162576296177043588996410284499020653102727544198408644121267031258042993239062180289430997100733886721044153093800423147634633774614235499799492335077447508978355633347593302093590973412659532364803988050577073411204422089621426720637309792116421278162532790576385303191764752897854346355018985621036997558089328651465662893971315642194564495834771850834575879524187314698344024656468348480248588868079054196115248181390914852041570131342774648144986702954511037153706322478526822207360058120314307930447049003310560602027405773489962565784073640423879046223701497135619128405418251580395886278353015183913018260793651040961675001612782214562929713957610022423388931397023937077341723752146702483352242560006268933898674387762222359803348044975590659553700265268339589814260724418787020725979010876399447762076953029696693893257640198669492462875462904127217133910557417314301368287955194713466500877528317336792947787814910322511441968063710997285581527195235476217682687675487039403923458878646028148852526451709651732701154346988145388052421730643564723329234756882228312104738691092803163794845144088121838876749666514338932830759069651789964483419614002049429083413780106026509926524817137566882437560460714860383595857763489750167233695960757523117969695707575684526288316241649421498129821551328887140209188269549872269313800064690626125246504711460869499809828991718807648878579992292317517311727916277177545529869760800172293063232237316905323640655758849005048572946846636632907107185707157376626736306571690149519777890952530909560722253042298618346738797912604814694436130356605549986990588779782897780007079028799158501295291924518539908502349165367091235209457205856579754436191317146709230858758286865976659223796724551559249442104101694945926881524798034742654564089838748619692387646444859913405130806127753558422091930279985292913949054832636525927877921785824398518967254765702091464460643712348707705462473995361282547719401024351236122195430249113095224040557407346763563104397221542710667084857408239826622842760497816971879866755044489431430610717630981897065758507071815773710563053389526345550864577635074236827608067853276421195806222598541953648843074695205429260990061467585561888930641354238836184139593472994258201976474002072373114186820075108770112737645104815794071743235599195813120469929221110581138535166875213879940719349083123110701134576985662427503993939033970457876369614229292395740415300254455772324120762610593217318576893521618090130003625792482048059100852532075287296135729108802204471706729962792123308592969071763505787897850747672457477907494296133651838888507920647443005546064081198195423291650918880674581404732504412213885941483440597585497976)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [27720487136205491995040316811323122677811533149282493073793446950629120547,171281835089376492041438329741393511290007530827781856621557743658362472143965043800092501097189277317536284905341545716289477198,1372891034845191099481817921693026102264853978710331915380038228,95142064858633937793710543665526109064338909407244287483744813177739861,1327738125577744043575328456812302820740901588799737922653887084,15482503027134267305618195554224948402730497376936451395290507159703527369311879535214,1041729053478947349437044,27720689357197657471781052483304202934072500134980613702172536783893535352,130763225647460334165126541981169088563032111751592935359404876264350890749105618947935709319633539164348193401,6446391101373560488822229392687751260130270035704940730607466014074984789547646,2967427747260402916223941404964564476467841,1652310916052453266335947548120672077939880207224314498,6446391101373573655671663217363552525621111096888784915104134915916246919780998,2967430405716394486055687212578685037157009,6446390438671098299556090189758747000121137856645729057826231986035873965775509,427146182987531329589776372923614411240551433717599919408329657075781663634045955840662,6446391101373537451356692384738413521676223709712580321674796395511199700195993,1071090330323864496123514824429692614977187201287614331724948222152336510459157789199416538215311216941318782687922,4823762178032802833083622094356788988802212721151491045113897571517695717732022079834415858042350054003729887397959001410510101217,8207183557138646914501286626,3383868273422615089163133176683259670522366609109109015929037525195491,2472506591164683164654126553410762443638145026202340,1399649191734169804177278520448147931104536038968980353826527973,8262797686615782008771680998,1399649191722197182764263763742223344950088545193500437735643879,27720487136205491995040316811323122677811289760367249253748359583613688552,1431386217985565492635831015536158884487753656976325977001007849,302755777152102818617428168497092076184977644266,302790409734931349011638561688340340239943965419,27720689335805495624838776813936275325041585427865662128087055227705989868,6446390438778938086224692748937415060469216379340277635516394275960288406772463,23238612482852622938003934053403255117115988721,8774371986013142753701063325913111729989241379167098133149490191678718858006611740726534775183549045115486205366082303,29856964829951874786206165037914880,6446391101373573652859472600053011834979209968186881550796403877144449582734085,40242836246231619887554211526122247,124242715843538027032569732757770131539221073206025,297767842154857184562405401256725060362,50971251630510769257067995950516217019407633234560702811337477414075363449209199375,196734181878692968323995854476166863632,39516441177356347854124539768992629445689728800426969932259135437375469872769764015455321302115527878656136261891293933731746316131295,3693334349455203296,323752451696438205055691286175895588979385891981399642694187924395158315222260111667279303851119512138296107380063023194461875254161677311]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 806938133876022462126178607617898924864339695454146002153933321435384262143562159364661094431905876445879015864536220326529505126958047470894143467942995924298822451821435043119269274777054740045219816748742712524253466734618124987074559342084445315132675364167772660135233940772610329317718342438175822236668117187695972438544698599162402754429190475572399660438306541505133953278296559809014170798159699409156203736898638410362727381805086861056572801310947510093149796957892899884054297328061980132508366773603547889817803120064997876281359309145330759245818569544108704371035395778108865578904070517233245740921519568881112977489479098576748011655195088783331490796991023780853466358615419863957182878942760220758881650606293647538542869622350415608400545769544896338234697784779917412929552365972203420925907628465560241234007979583480524395486802166429543275400083757955093631555448245648328127615147761578065652509812952647394238638958593922351415492313152578016038454948723679804400900343275775211012012487516566885362536791798888616698093002984206441705415287789828705541886956160669389043438130732552977959433722555468553641600279580634865619068087017320578646003209608185695802715666608412859536558421903694425429607368966252646536445066994537151636719941972375034713529235506906570562907732364647859950767278848597791360561547104791800552558812650847945056537549163165163468541106196457390945229388352069459014610599377837862685910991072188841875023181498850081065401465479756753696629633431779203291395824879062838270151099908789320568377691296636135594197879393467202119051131680730687443371738178859026236832020742789989488038975714913062861212017964069393281173696856124146276809529497167254009265781118920542853764056083267148872830503835386926991156711297179937537840508231518659090272525384839091720867413678772325635768771981040770289816913841048289266077075414562644688384481978328581333515889849121310762891107286409207519495791964156864109167760058150789214890147784156782540520673433968961230696297185362419924949786992682175703050017974100772694807472283699705586598840292474105884062169252724881619058814435384629985706633967671975083219150534390294550871501782725253567682544278244810884560029949306135779840353228214595189696234526032662772293594808788006105829861816559918631705247541092583950781956701979652867757837986043215729849798926711691395844345475040019703084171160504194795508004160521245435180585502165091929500660725272226333356782468792338949995939482422554851095554606383736932637104764399041204711880423948588145687887381325240587275543702915831394047696560615247068980240196702957858926402070245670546091819962483762277270849949008622776456340644355696363739158427445179590625458577312632441413038911588258584306485461844661196173634161053201355107443065699226737626427247682892684432697235602973036903129715720361054690502993213904784240163480697894991084733243940538100482192)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8774371986013097952243833441728041901893109410875042484259474857869993805517130144352305558575203564309431122579791189,1071090330361948634039434800245799357813722888921886722794611148605913867372032500640326904437437974113110781435328,71879987767454730976901079585476301991494644478886517887225093811212367288210271557186944206641943242013868348653443325433,3543956952885946773847073827376882755418286256872988569730240759035964789801319067386224127]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1644537404384181040967618282739604750219774099712506705185082275163566417782909727542675008936915917931282550360130643101284281492193644169239880563232485004480818820548429443624313332041569564595955362623468076568157168726133229084221824502791178620272934678409254403069270140732941541950526748500468302702127239426100403799202824173058063722795377968762725009521483053587362259993451701852525389321708545129437067731544687603714537865301307910438247201322360640299186383761426558758058614888593590686542917701803435129130482783544280983157625808424619400127995203569902830841814286708871874903839803020283708493839791310766953535242442617686494165379722140445506559582219308225719048325639515700300826856413827130603243220337828823697018017349148372906294370983933099474258126989043476508188021152623153979334025115051278993329305809073249024805651987917563851014797435848295977270825610587874089923923521222036474105635474314399750196921694767511717240399789959367699267803683038558349302442328122600448780307073295438542737531005929315098154706671725273340636728954393916092208917945175021919639561589744408533052025206815196387881912721266839521410804800626413324850558777849214668295092958935605288422914513548652669391710949046040441120210229219072596364152158760435834368029013794755067314534052433237191050602854968445300488013488208647557935842610159667238320596552181592982431954161853037590503054778879633932432040286277708219135827423833971347221788435846888331925124501841138089709795653914111265244803441654584146195964323334637846057623904275672491610086925162758392530151286257606003757059027395711872080269408678132695209047267810570608766472320698050109380338855081612950738686022723900410456191436480110452777335520448382716794123416179815155384313833459782830604406114308127801934347579698880486882600060493465903446172357960649061852323317412314416177156887694586989158449227196764610661696842407876311331200794478482800656963348396343618389399556743465455373779746037740875529645853709263319302117124391925440803963510800994022455467262483866048789255264682724741541988450191208568596555895376497176704516234677635748186213662959344506203709056422071965691307896879654855623631709838269081438527953776426344804279568231939361446696488183311522033183899598376512811871319776616471836616005616065301466436904683696173168424435585554528799967863293353833792041718783128957682531420085749824232432225202345622831024113207410288363108631425849216900676298039740072170833963268084194450725091841864507481490036747266381524614947852037511233359046829313802015664406554985032687548738847898596370628527155506873822229904621919440915164442115646233812372988821598874100180207445614341640007928667696802378110097149032467108336746702156943999406396331123465055204565100032946593039666228)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8497326630348417752127256405893604222030159666520631434696419343369564120510468881140681611398588789222575615395339969,1037271317134167058124600918801519476835824635110547921333879980343756384422280392515500589045367882862670834147019,8497327081323677926892356995943408164177291282064427858126282828131296028656329201183351374521869497468373881430580948,69610107143991307067814702422034911540130101652477285940893586070869122910616851046013032087779230493955404125776986087126,82973918217932999321108822242157779108289161371532016634561305270546678376578231837742505807371275357910990954202,3287821887452642070041234134081212486774803884096529996638255481522165143485502696728927963,40242836246231324685605844165336796,329669314529127011824483075406943395549,1037271317178961952968157003012668322447193520672980831278989818808337747972097229773928304259772602535386460298979,297767842154857184562405394659655294694,24309140885626566414948165253271219629915741927,32453885830529675334199533073833709,38313243082525767351176026633343068502335224,229802758305451022305202182212197467883212919686384576499626510532507361976057,1904775371551987708387763943126215073737570393230690393641330925406223773795983098,28052094519704156841990263229966052752258310081235304087541533478500802300,6364974125737375899576852905089355829425413434524327215583467345230752884301569,562242375604308433645466249433860534404541177785207072114344634011606699975939993932885377724660899225467,126620033829854377212475698095888608012185624403143056803452145671208929862774383350424687309437456357288681340,130748331338362365249452493216515211789207300705835856017524376608016647981404534315436780482397283219310485385,35737916336516325905704919169079069139640202,5449914949592778427130126064371598039609362217594321665492423134630277414938432280955526888884896711458267019,6110442550997919022474042482218599078558772934474786629128848720373711203251915905679692232180612909185998732,6257226462421283599217135019517932642769753093781556621048054406094474267321578933396173419579660953125494669,6293922440277124743402908153842766033822498133608249119027855827524665033338994690325293716429422964110368654,6770970152403059617817958900065600117508183651355251592765274306117144991565399530403857575476329106913730447,6917754063826424194561051437364933681719163810662021584684479991837908055635062558120338762875377150853226384,6101515584825899562971782220160690608875628853275534023494813674754377267650449,126620033831768221596660833529714547460913543097827080055483706553081479143383092224724141242258030387183853461,1047492174499193675175932022569895517190332491125829839356307949116445921649396005719882322300743115930981441314721,8581055893112037538608589401236712296661936940079361844569421916709279286448802519382553588964307044261786838789889956,302755777152102818617428168497092076184977645478,304718242729573513453883311705085131997503922087,87876359228822850738916022164063790332556642907762956593706456143994796,20742921002626249493212973636863247633297891531414483409417305641742010162225725148499947710566948473452290279585124616085451,169926008853524087251845181126070619951348347009759220253197722805369853528384741333910421143399028802798439965467873301263130583,2517925612677739689120331443711951128815444726066118341910056457153965277645015178873731595176006424427569858180254378469882512829754518904831]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 125161215645453242903051560671660501382003520916003524933083183505082459465602349558281475880815783918241399823530865008567694349929945923713073935962010345523608474659206071370142953406291159108514275499322709979122894522730461404055043294067773166748882136124686524286215857638090411484907075002742168566549873095844813470305940624267174809196333850897816697103148644756693260620851395177728763869657960757157363378356380063148301965393255850101492968226696602768300431780641786631596078604069850057012941781971586794999801215369330169909005739789966409477589428163283075124767169167744146148564773200773458598972353576429019245648726072763078479619294841852626354166495838633217226947089363390585776074512944998033939811663212475967470357672266332136540697943377886304321252677220816873175299921215066781068913405072531831807551084912739318467684518337145259443452801605183779141603579298950388386257056635292079052918972909855160034422832708964818864273854239445094084184592089729356176025959363420356736681343897268458252627906231245895403979128394009291584665628181715856255288508139340155977382740564656965541382959117348550225207895191780129377328307217255838173556955492365442193318054632754091183327217340445488790951335150284434953466999494586273678415147117805641224366561108223994838167137062913869677094049617335920513869853708592397701851986672133661676305685496234741737432273003521649489997955319977043768569436846848697204163416044311412149697287375338406347234418849489028210522015164549474256028082744006121605054700649982730693700026010098041715687421472487766972072885361698592745824709270731027455124051327882183764997789397988163482938824512815117938419819060261174234277968764268437204136833997468015451165077044475067237739891774824021492795174809444413139945196668867757881610766533335407310604959973298728562033125310690137933869345641034942751416142820333028907455440538511790734851889116450354371006600384934284284254073467590646683407618837961645930186911829028381651145089601071479109680293671891760277157185185088790432378361026014561594132933115622650501807236940760459397033757005847238438626236984095757501055047337043770464090905742304765930194553372464403946762998768144918816094135502366149737322187652775404644610918294355476526697043764511247995907364101430479160341496642525725105753674791642843033740384978900097997646768247646104442748226784191004940302958474245960087208533760656406244111973839118361130135557314399468387752956184975868375727709369144235409285687729023835380018194136252143538598653513915934733918302663067438548174756922036094839141051571159397036984283042278758444487049934464050787471059228142499872921983337964076170421731567729714213251587179718780902753435101518453467110118658859104541240810219264088265759084246318058841681209899885785884811697052370706025812494411200841347333572251381296562892892973078482536929029425505108038160058705007240579887646208252853161853410422759076417184426027212670670152466537150436)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6364974125737375899576852905089355829425411440682333538209657989520162463785005,126620033829854377212475698095888608012185624403143056803452145671208929862774383350424687309437456357288681523,309093609491354906170977708530914708807451306134262208722771817865017479975054920984000169266389612043090730051280953,35988368146903161076877402135587592096292928,20455296766265457861255987939255847834671718627176194115,83124224943230524480791242817917860469266668588056135322451627409732355351916142561701586063260078305553613430852,37731153502362659444699427310902674414972083268342554775728981672975766598516781795181802405837615944058777215045,33137962532926096777470400856819010062534972193366924724672280974090565735133002597856956585943255782163793074061425615413320,8304979715248758315169479452203947243033248114805278526037171705790288703515089698187716010779792290280387838728052809,20586999986313532177729912997970582788823388538382950474,8664786058560177887703117792340330179856712176548272335434627617486207029008423846757941982876410655123452806381543500,8304959574147568446775717072018349177678901340951739088285960520062916843290463087399114620002140954212089303903871057,316485093418295527114170455069693020508052002818296962993755860895226032743175100669696898037288909196370295990100051,2532094848953179391352649388285253294550641099851876013856952959350114089665505633775973450397555602596938681778891235413,68942213587457369644267341692296278645250465372798456181471950752905237511096969034066949867159911339640557187255159070807,69610099754461496045737683790863690122500604035597763877234769068915473988463415648041281072157195508922232281219115098200,82973918217932999154206316058934118840660500093391957233993225119678610977385838738819163485336270229814359728218,993682366795638952932277543959516066554883710570189113172756160823371894286724898706556225330328208931699124445275,8304952660038204760610694165387472229878106156407923777686121494104442034194197489783552897463576470120690122901004381,65442646013431767814490816618637,2532094848953179391352649388285253294550641099849888256985888915752382673447575218169362343845406283827933312124125814929,271466189049554295003188015751516451212515011291239534311845654404605351718027222629358303688675001462793573253742672576136716455,66314155801088675528019800072360,169926008853499458141887723838118256549550914986326812403290107683556570293832267587932381277014839029988471595002752430969561268,2532094848953179391352649388285253294550641104375225490387258223440422701426290764268895846204943067061369648893191626953,1037271317181201697710334807223225764727761964951102476775807617571443324556087377701462418291910069839812121174414,69610099754611674312715266919190392296337530124263062231656072437240901544533088471509813278451428659439013648816744276444,570245937189779136766718589218323427179528388456848297980748172602438369112195986150355350694742814453498222565634621497778687]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5266711086565034671651750971528577121330535372738325352325954672383297550014919850172742515316449706950591510454496460398840987211593351936033623331645520262520446105025627739731039711219687068744863311346569180231822988315841768099343258727691789248740107669456663775033620190438291936113162203964591243748572360395200365567371655129766205526435207290208803845805570651586354814070780720609387769860352178037784290736946838283795105163762017512588160788847311801238334722777166317607120938940928872003993184168819205718026041825090269623872446335428450130760199467746388900337450282210631545112542672593114708455386019635591248669882406555578599605450368762272005734793262147564191379808148324497934437325452619833066853642639327873290446208455625223583599084956275065178204458250659757831448028385181331199968187197064876426244816088860022318699397840257977996411769327391776459694073797881751512185560093578030465309905027595597915372539345798277349082112465436110721059743060877105776095886539998441003862592453705710390910482735251809937217119016324122520046699114078785353681117595414706317660018021320033365608731358811947094737832508133943796844809435772676092786173397546700998110855684812495935747247289732964016296081568538215248322940339313721759125354712993154810582053532913435010988443977415080755952710402608411965527482731618877073786890927341384650536157016007761354693540777204103940729153977271673906002518790464249272211086484114993317788778769199022292016892888133143028595474489239444264045987218885300667942550976408497748051140385619717070614427445503325435299431245598025915591600407922035674953533791894894977451735276437586762285526240448415314776515836803474948281885198341536170745995509882508106196054734233398908640219879178828061767064656070021504430057046429937267489222632210255915939532457689001614790477286291343404855469476841415176122230447899859094875480364797301173173359144901370461546688733937231748537904437724737731076936641711952106046560457537146553304932672585481654050726813857509744657199949619625772207231662815216323815605378814045768161824219050641748707819371820559685292686793883823425818984113469708377964442666372590544546715028134268898884083229971187488308748357358611932067885248317989007377555769501755991211879485667063202618183040997089863027553436861274199973685246294942883588599776373296867742882189774079721651959939840057382916403474877304328748957355543845465083830689708749730897726048177832441082939071317671993734387291464593628754603608730117012538502218046265227305127087360384809559414876791093705837761081058673738490394159229706966634955561093374748752890239111417584647547792430077483528874151405959999020139266817675970824656742140049990274883971132240450020661137841968793802162685219506960631779049289951081594622923770555886125201912114941138759333172071251392609341492815245538111237673258517652031404963312623193662235125925524340563135910839088683851930608113589859087587285377700457533785089347208472584602842789316614772776407766017574446347433806901718578019547075569641478753190887338117539996645582416457374918060)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [562238000368515542815617133839468276723803330485715491912052246948661352192376981162806695238080204481142]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 119 s9 8704 (Replay.Compact.unpack 119 8704 19844087229003878264343748081557565627153011614691608153787718730151994906902890312522170525870678057596818417352058367109040674326032605631875007627082087215515191934657214975954414125050257330240694958908806481906019686190136644138031047579545755399001981928508478117446313335927441351238491965199715367172193520588852872911177307095596190980579592254066809765293672863224570291162335879350268373914983698668397979789479887608551660699157450423075370262824700953306392583327116419068667511939302449329238007449194280663259492617501937277853153049503218250272430909055399878766815970647073078898864893287366878430676745766707730681978723118790873632011864427696603614977077792693350473029526113954588062714756950667331440)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345755866212228835909162353904697816172413133906934187093854782056 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 8822
  rw [show get s10 8822 = 3618503004345755866212228835909162353904697816172413133906934187093854782056 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345755866212228835909162353904697816172413133906934187093854782056)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b30 : f 30 = false)
    (b32 : f 32 = false)
    (b33 : f 33 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b79 : f 79 = false)
    (b86 : f 86 = true)
    (b87 : f 87 = false)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345755866212228835909162353904697816172413133906934187093854782056 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345755866212228835909162353904697816172413133906934187093854782056 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=53 ∨ z.val=60 ∨ z.val=64 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=152 ∨ z.val=155 ∨ z.val=158 ∨ z.val=173 ∨ z.val=174 ∨ z.val=181 ∨ z.val=205 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b20,b22,b26,b30,b32,b33,b49,b51,b61,b65,b67,b76,b77,b79,b86,b87,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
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
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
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
  have b30 : plus l z d 30 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 30 = true ↔ (∃ i,(z i).2.val=29 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 29 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j4.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b20 b22 b26 b30 b32 b33 b49 b51 b61 b65 b67 b76 b77 b79 b86 b87 b90 b102 b113 b125
