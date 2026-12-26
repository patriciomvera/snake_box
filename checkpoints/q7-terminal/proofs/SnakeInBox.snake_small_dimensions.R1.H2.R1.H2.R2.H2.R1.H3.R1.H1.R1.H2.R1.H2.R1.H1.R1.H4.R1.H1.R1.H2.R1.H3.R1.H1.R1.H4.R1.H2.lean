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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4211067) (leaf 4522433))) (.fork (leaf 46734412128261) (.fork (leaf 4440547) (leaf 101716973625397)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 4407807) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 442166977231) (leaf 57842559))) (.fork (leaf 130303738880045) (.fork (leaf 141304224768221) (leaf 62129454243881)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 42548682827) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 107211444477955) (leaf 86322065858587)) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 72018749857795) (leaf 4391253))) (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 125908377247941)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4473269)) (.fork (leaf 41206341687) (leaf 114912724033677))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 112706183602189) (leaf 141304358904001))) (.fork (leaf 59930162339885) (.fork (leaf 56318661) (leaf 103915996946589)))) (.fork (.fork (leaf 689) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (.fork (leaf 475457037097) (leaf 4588029)) (.fork (leaf 54225993848) (leaf 55794309))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43219853397) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))) (.fork (leaf 4489677) (.fork (leaf 66528440279127) (leaf 138005018599635)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 38118957065) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))))) :=
  ⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 137997098901563)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 139105066770555))) (.fork (.fork (leaf 4391291) (leaf 57731273482311)) (.fork (leaf 130307766132963) (leaf 452503003883))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 12 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 601) (.fork (leaf 123709890928797) (leaf 911196409186092210184163819568))) (.fork (leaf 467537224469) (.fork (leaf 85218258280467) (leaf 673)))) (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 4506029))) (.fork (.fork (leaf 4424189) (leaf 4538837)) (.fork (leaf 113812943986823) (leaf 455724622579))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 8 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42817151055) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 107213323526147) (leaf 28039358603267)))) (.fork (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 4260137) (leaf 132505178579145)) (.fork (leaf 58384681) (leaf 97318390046765))))) :=
  ⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374829) (.fork (leaf 119311307448517) (leaf 51809779796))) (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 42145980485) (leaf 57285435))) (.fork (.fork (leaf 141304224686273) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 106115288719541) (leaf 43756789853))) (.fork (leaf 94018647187587) (.fork (leaf 53926305) (leaf 123708011454609)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4538779) (leaf 48453926946))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 4374827) (leaf 137996964618299))))) :=
  ⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342099) (.fork (leaf 58384741) (leaf 841863304062557166928214507540))) (.fork (leaf 139105067229307) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585)))) (.fork (.fork (leaf 4391269) (.fork (leaf 49796268086) (leaf 55531042021381))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 112706183635021))) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 85216110829595) (leaf 15940131898786537499)))) (.fork (.fork (leaf 44964896879) (.fork (leaf 846815668756404478286534066198) (leaf 96210421899303))) (.fork (.fork (leaf 4440533) (leaf 66527500754985)) (.fork (leaf 55614063) (leaf 42682916941))))) :=
  ⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 31339772813353) (.fork (leaf 140202833862871) (leaf 53565813))) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 4424177) (leaf 57465681)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 130307497500845) (leaf 120407060602907))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (leaf 4276601) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909)))) (.fork (.fork (leaf 4243837) (.fork (leaf 51407077454) (leaf 4473317))) (.fork (.fork (leaf 453979579121) (leaf 121510062301325)) (.fork (leaf 141304224751841) (leaf 62125695672361))))) :=
  ⟨⟨⟨(monoC true 21 8 (by decide)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709622509781) (.fork (leaf 16516610251866202171) (leaf 106115691372719))) (.fork (leaf 42686259806) (.fork (leaf 113811198697607) (leaf 58203051)))) (.fork (.fork (leaf 457201197817) (.fork (leaf 647) (leaf 55528894341157))) (.fork (.fork (leaf 4587981) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 4473267))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (.fork (leaf 99515801968661) (leaf 64328477483107)) (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 4292907) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 70926889607261) (leaf 117111747322053))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (leaf 65424633258023) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4571549) (.fork (leaf 57105189) (leaf 141304358969569))) (.fork (.fork (leaf 85218258542619) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 45636067449) (leaf 443643552467))) (.fork (leaf 136905775308983) (.fork (leaf 58022805) (leaf 4235779)))) (.fork (.fork (leaf 4489725) (.fork (leaf 66527500738601) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 123709890896077)) (.fork (leaf 69827109511271) (leaf 4588017))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297))) (.fork (leaf 4456905) (.fork (leaf 16228415060087103611) (leaf 464449839883)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 123709085556881) (leaf 137997098901619))) (.fork (.fork (leaf 58384693) (leaf 70927023825015)) (.fork (leaf 52212482138) (leaf 631))))) :=
  ⟨⟨⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 437334549187) (.fork (leaf 121509793800269) (leaf 68727597867061))) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4506031) (leaf 141303956250817)))) (.fork (.fork (leaf 76425118900227) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 124801482776611)) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))))) :=
  ⟨⟨⟨(incC true 4 8 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 100617059360903) (leaf 58399683))) (.fork (leaf 11545476112387) (.fork (leaf 655) (leaf 67623924883483)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 56628540153895))) (.fork (.fork (leaf 473577759523) (leaf 583)) (.fork (leaf 101716972740661) (leaf 4538827))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 46734143692805))) (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 58384761) (.fork (leaf 140204713140347) (leaf 4555201))) (.fork (.fork (leaf 55530505150469) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))))) :=
  ⟨⟨⟨(monoC true 23 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 59 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 138003407855771) (leaf 4432411))) (.fork (leaf 70926889525345) (.fork (leaf 16079778123998781467) (leaf 665)))) (.fork (.fork (leaf 141302345244833) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 123710025162959))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 123709622493385)) (.fork (leaf 69826572574767) (leaf 16516663028425121947)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 86322065793051) (leaf 56531679))) (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 55401045) (leaf 4522421))) (.fork (leaf 615) (.fork (leaf 139103053652125) (leaf 141304358772929)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (leaf 4407759))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58186665) (.fork (leaf 62129453998121) (leaf 54494462076))) (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 4506061) (leaf 66528440279095))) (.fork (.fork (leaf 138005018599603) (leaf 123705863938193)) (.fork (leaf 57645927) (leaf 40134925950981))))) :=
  ⟨⟨⟨(monoC true 30 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 17 35 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 46732801122309)))) (.fork (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 4210987))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 48934106603603) (leaf 58384717))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 70926889607285) (leaf 124808194449539))) (.fork (leaf 134705812644067) (.fork (leaf 98416693764227) (leaf 55253571)))) (.fork (.fork (leaf 40669405231) (.fork (leaf 139103322218701) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 66526426865737) (leaf 123710025179351))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 56171187) (leaf 138001394393243))) (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 58006419)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 62129454227497))) (.fork (.fork (leaf 639) (leaf 439079592649)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 53332555767885) (leaf 136904298930377))) (.fork (leaf 136904835801289) (.fork (leaf 16480616639220310139) (leaf 45631544647683)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 4276521))) (.fork (.fork (leaf 114912724066449) (leaf 58384685)) (.fork (leaf 4522491) (leaf 51944013910))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 67627683438675))) (.fork (leaf 822024830477183337389646970892) (.fork (leaf 141304224555201) (leaf 123709622509769)))) (.fork (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 114912858317001))))) :=
  ⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 62128917192777) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 70927023743073)) (.fork (leaf 85214231765019) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 67624193450011))) (.fork (.fork (leaf 4456927) (leaf 111610833232003)) (.fork (leaf 53942691) (leaf 56628003282983))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 5 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134705544077493) (.fork (leaf 4596271) (leaf 4571547))) (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)))) (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4391251) (leaf 4456953)) (.fork (leaf 139105067163771) (leaf 95115071070253))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4571537))) (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 123709890928845)))) (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 53332287332425) (leaf 85218258313243))) (.fork (.fork (leaf 15935627749403353115) (leaf 56138415)) (.fork (leaf 871577492225609516479488393296) (leaf 671))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (leaf 4473301) (.fork (leaf 57731273269289) (leaf 455590388467)))) (.fork (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 67626341195803) (leaf 1267728283084220674327277207680))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4358451) (.fork (leaf 136903762026697) (leaf 1129071441495734758279361364040))) (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 463241732871)))) (.fork (.fork (leaf 125909315919971) (.fork (leaf 4522465) (leaf 54680061))) (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 4407803) (leaf 4268551))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506085) (.fork (leaf 4522389) (leaf 55433817))) (.fork (leaf 110510650499207) (.fork (leaf 435857973953) (leaf 4391281)))) (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 5218911))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),⟨(incC true 3 7 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 62128917192781))) (.fork (leaf 476799378221) (.fork (leaf 141304358985919) (leaf 70927023808625)))) (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 440690401997) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 38655893521))))) :=
  ⟨⟨⟨(monoC true 9 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 5 (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912858317003) (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232))) (.fork (leaf 48185458718) (.fork (leaf 55024167) (leaf 137997233119291)))) (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 58384727) (leaf 140204578398331))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)) (.fork (leaf 61029808365607) (leaf 452771472107))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 42 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53002939) (.fork (leaf 121510062301381) (leaf 467805692693))) (.fork (.fork (leaf 141304358969537) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 460288582399)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 681) (leaf 62128917192783))) (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (leaf 55777923))))) :=
  ⟨⟨⟨(incC true 2 4 1 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43085619283) (.fork (leaf 66524279119913) (leaf 53746059))) (.fork (leaf 54428711542787) (.fork (leaf 4424141) (leaf 138005152948451)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 4555265) (leaf 4473289))) (.fork (.fork (leaf 16223910910703919227) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 133606032564323))))) :=
  ⟨⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178579089) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 4440517)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 66528306044981))) (.fork (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698)) (.fork (leaf 80823165411331) (leaf 62129856897103))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 56498907))) (.fork (leaf 140200551833775) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 54483429) (leaf 114912858316945))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 131403384971311))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578693311) (.fork (leaf 70926889590897) (leaf 85216110813211))) (.fork (leaf 16084264681195659291) (.fork (leaf 136904835899593) (leaf 55990941)))) (.fork (.fork (leaf 44025258081) (.fork (leaf 112711552966797) (leaf 442032743119))) (.fork (.fork (leaf 57826173) (leaf 134702322065461)) (.fork (leaf 121506840682651) (leaf 466194883345))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954))) (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 4276531) (leaf 136904298930389))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 16512158879041937563) (leaf 139104127590573))) (.fork (leaf 102814874558491) (.fork (leaf 4456929) (leaf 72020360470531)))) (.fork (.fork (leaf 138004481400955) (.fork (leaf 4243757) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 4555189) (leaf 53188935))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 26941055115281))) (.fork (leaf 120406925860891) (.fork (leaf 16512123694669062235) (leaf 56335047)))) (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))))) :=
  ⟨⟨⟨(monoC true 25 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358985967) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 43354087511) (leaf 440556167885)) (.fork (leaf 29140078338053) (leaf 4538829)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 123708011454621) (leaf 472235418401))) (.fork (.fork (leaf 4440499) (leaf 51132995575837)) (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 47782756376) (leaf 133606166782051))) (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 58384719)))) (.fork (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 4473299))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 128108474425541))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 123709890863261)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4538781) (leaf 467671458581))) (.fork (.fork (leaf 141304358969585) (leaf 26941189365801)) (.fork (leaf 136905775325399) (leaf 62129722662957))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679))) (.fork (leaf 96216999387271) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 4465183) (leaf 118210990497927))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012))))) :=
  ⟨⟨⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 132504104607917) (leaf 16476112489837125755))) (.fork (leaf 56695539) (.fork (leaf 127008962797667) (leaf 54712833)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391293) (leaf 42280214599)) (.fork (leaf 67627683438643) (leaf 136904298930391))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(monoC true 22 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 1188499817268455151218130681952))) (.fork (leaf 123709085573325) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (leaf 478275953455) (.fork (leaf 7147429601283) (leaf 119311441666247))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 43891023967) (leaf 67623924949019))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 441898509007) (leaf 57809787))) (.fork (leaf 39058595863) (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403)))) (.fork (.fork (leaf 88521223397525) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 137996964552763))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),⟨(incC true 7 14 3 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 58384753) (leaf 139105067032699))) (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 40266702889))) (.fork (.fork (leaf 139103322218709) (leaf 911196409186092210183895384112)) (.fork (leaf 4440477) (leaf 57072417))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),⟨(monoC true 14 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 70926621089889) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 140204444672215)))) (.fork (.fork (leaf 4489633) (.fork (leaf 57990033) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 140202833862863) (leaf 438945358537))) (.fork (leaf 4489713) (.fork (leaf 67626072694811) (leaf 127008827564131)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4227369) (leaf 123709085556937))) (.fork (.fork (leaf 4440571) (leaf 4555237)) (.fork (leaf 454113813233) (leaf 42334217674757))))) :=
  ⟨⟨⟨(monoC true 16 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 141304224686305) (leaf 136903762043093))) (.fork (leaf 461630923525) (.fork (leaf 58219437) (leaf 70927023808609)))) (.fork (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 85221748859011))) (.fork (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414)) (.fork (leaf 139104664461493) (leaf 577))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 20 41 7 (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 17 35 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303956119769) (.fork (leaf 4563499) (leaf 4407755))) (.fork (leaf 112706183602251) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 64328745918563) (leaf 46734412161093))) (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384737) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (.fork (leaf 125908377215173) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797)))) (.fork (.fork (leaf 4505991) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (.fork (leaf 86322064891931) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 46173003905))))) :=
  ⟨⟨⟨(endC h 47 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443777786579) (.fork (leaf 58039191) (leaf 4268551))) (.fork (leaf 4555261) (.fork (leaf 66528037642313) (leaf 643)))) (.fork (.fork (leaf 53762445) (.fork (leaf 54429248413699) (leaf 4440525))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 4465183) (leaf 464584073995))))) :=
  ⟨⟨⟨(incC true 8 16 6 (by decide +kernel)),⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 62129454243913) (leaf 633))) (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))))) :=
  ⟨⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 132507057823917)))) (.fork (.fork (leaf 56515293) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 70926889590881))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 16079760531812474907) (leaf 657))) (.fork (.fork (leaf 4587999) (leaf 53975463)) (.fork (leaf 1030033818471898054197563752480) (leaf 473711993635)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 109410601984131) (leaf 56924943))) (.fork (.fork (leaf 4489665) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4211067) (leaf 4522433))) (.fork (leaf 46734412128261) (.fork (leaf 4440547) (leaf 101716973625397)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 4407807) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 442166977231) (leaf 57842559))) (.fork (leaf 130303738880045) (.fork (leaf 141304224768221) (leaf 62129454243881)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 42548682827) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 107211444477955) (leaf 86322065858587)) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 72018749857795) (leaf 4391253))) (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 125908377247941)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4473269)) (.fork (leaf 41206341687) (leaf 114912724033677))))) (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 112706183602189) (leaf 141304358904001))) (.fork (leaf 59930162339885) (.fork (leaf 56318661) (leaf 103915996946589)))) (.fork (.fork (leaf 689) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (.fork (leaf 475457037097) (leaf 4588029)) (.fork (leaf 54225993848) (leaf 55794309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43219853397) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))) (.fork (leaf 4489677) (.fork (leaf 66528440279127) (leaf 138005018599635)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 38118957065) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))))) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 137997098901563)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 139105066770555))) (.fork (.fork (leaf 4391291) (leaf 57731273482311)) (.fork (leaf 130307766132963) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (leaf 601) (.fork (leaf 123709890928797) (leaf 911196409186092210184163819568))) (.fork (leaf 467537224469) (.fork (leaf 85218258280467) (leaf 673)))) (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 4506029))) (.fork (.fork (leaf 4424189) (leaf 4538837)) (.fork (leaf 113812943986823) (leaf 455724622579))))) (.fork (.fork (.fork (leaf 42817151055) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 107213323526147) (leaf 28039358603267)))) (.fork (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 4260137) (leaf 132505178579145)) (.fork (leaf 58384681) (leaf 97318390046765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374829) (.fork (leaf 119311307448517) (leaf 51809779796))) (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 42145980485) (leaf 57285435))) (.fork (.fork (leaf 141304224686273) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341))))) (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 106115288719541) (leaf 43756789853))) (.fork (leaf 94018647187587) (.fork (leaf 53926305) (leaf 123708011454609)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4538779) (leaf 48453926946))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 4374827) (leaf 137996964618299)))))) (.fork (.fork (.fork (.fork (leaf 4342099) (.fork (leaf 58384741) (leaf 841863304062557166928214507540))) (.fork (leaf 139105067229307) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585)))) (.fork (.fork (leaf 4391269) (.fork (leaf 49796268086) (leaf 55531042021381))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))))) (.fork (.fork (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 112706183635021))) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 85216110829595) (leaf 15940131898786537499)))) (.fork (.fork (leaf 44964896879) (.fork (leaf 846815668756404478286534066198) (leaf 96210421899303))) (.fork (.fork (leaf 4440533) (leaf 66527500754985)) (.fork (leaf 55614063) (leaf 42682916941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31339772813353) (.fork (leaf 140202833862871) (leaf 53565813))) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 4424177) (leaf 57465681)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 130307497500845) (leaf 120407060602907))))) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (leaf 4276601) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909)))) (.fork (.fork (leaf 4243837) (.fork (leaf 51407077454) (leaf 4473317))) (.fork (.fork (leaf 453979579121) (leaf 121510062301325)) (.fork (leaf 141304224751841) (leaf 62125695672361)))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (.fork (leaf 16516610251866202171) (leaf 106115691372719))) (.fork (leaf 42686259806) (.fork (leaf 113811198697607) (leaf 58203051)))) (.fork (.fork (leaf 457201197817) (.fork (leaf 647) (leaf 55528894341157))) (.fork (.fork (leaf 4587981) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 4473267))))) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (.fork (leaf 99515801968661) (leaf 64328477483107)) (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 4292907) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 70926889607261) (leaf 117111747322053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (leaf 65424633258023) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4571549) (.fork (leaf 57105189) (leaf 141304358969569))) (.fork (.fork (leaf 85218258542619) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573))))) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 45636067449) (leaf 443643552467))) (.fork (leaf 136905775308983) (.fork (leaf 58022805) (leaf 4235779)))) (.fork (.fork (leaf 4489725) (.fork (leaf 66527500738601) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 123709890896077)) (.fork (leaf 69827109511271) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297))) (.fork (leaf 4456905) (.fork (leaf 16228415060087103611) (leaf 464449839883)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 123709085556881) (leaf 137997098901619))) (.fork (.fork (leaf 58384693) (leaf 70927023825015)) (.fork (leaf 52212482138) (leaf 631))))) (.fork (.fork (.fork (leaf 437334549187) (.fork (leaf 121509793800269) (leaf 68727597867061))) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4506031) (leaf 141303956250817)))) (.fork (.fork (leaf 76425118900227) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 124801482776611)) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 100617059360903) (leaf 58399683))) (.fork (leaf 11545476112387) (.fork (leaf 655) (leaf 67623924883483)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 56628540153895))) (.fork (.fork (leaf 473577759523) (leaf 583)) (.fork (leaf 101716972740661) (leaf 4538827))))) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 46734143692805))) (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 58384761) (.fork (leaf 140204713140347) (leaf 4555201))) (.fork (.fork (leaf 55530505150469) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593)))))) (.fork (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 138003407855771) (leaf 4432411))) (.fork (leaf 70926889525345) (.fork (leaf 16079778123998781467) (leaf 665)))) (.fork (.fork (leaf 141302345244833) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 123709622493385)) (.fork (leaf 69826572574767) (leaf 16516663028425121947)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 86322065793051) (leaf 56531679))) (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 55401045) (leaf 4522421))) (.fork (leaf 615) (.fork (leaf 139103053652125) (leaf 141304358772929)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (leaf 4407759))))) (.fork (.fork (.fork (leaf 58186665) (.fork (leaf 62129453998121) (leaf 54494462076))) (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 4506061) (leaf 66528440279095))) (.fork (.fork (leaf 138005018599603) (leaf 123705863938193)) (.fork (leaf 57645927) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 46732801122309)))) (.fork (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 4210987))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 48934106603603) (leaf 58384717))))) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 70926889607285) (leaf 124808194449539))) (.fork (leaf 134705812644067) (.fork (leaf 98416693764227) (leaf 55253571)))) (.fork (.fork (leaf 40669405231) (.fork (leaf 139103322218701) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 66526426865737) (leaf 123710025179351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 56171187) (leaf 138001394393243))) (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 58006419)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 62129454227497))) (.fork (.fork (leaf 639) (leaf 439079592649)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))))) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 53332555767885) (leaf 136904298930377))) (.fork (leaf 136904835801289) (.fork (leaf 16480616639220310139) (leaf 45631544647683)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 4276521))) (.fork (.fork (leaf 114912724066449) (leaf 58384685)) (.fork (leaf 4522491) (leaf 51944013910)))))) (.fork (.fork (.fork (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 67627683438675))) (.fork (leaf 822024830477183337389646970892) (.fork (leaf 141304224555201) (leaf 123709622509769)))) (.fork (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 62128917192777) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 70927023743073)) (.fork (leaf 85214231765019) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 67624193450011))) (.fork (.fork (leaf 4456927) (leaf 111610833232003)) (.fork (leaf 53942691) (leaf 56628003282983)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544077493) (.fork (leaf 4596271) (leaf 4571547))) (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)))) (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4391251) (leaf 4456953)) (.fork (leaf 139105067163771) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4571537))) (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 123709890928845)))) (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 53332287332425) (leaf 85218258313243))) (.fork (.fork (leaf 15935627749403353115) (leaf 56138415)) (.fork (leaf 871577492225609516479488393296) (leaf 671)))))) (.fork (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (leaf 4473301) (.fork (leaf 57731273269289) (leaf 455590388467)))) (.fork (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 67626341195803) (leaf 1267728283084220674327277207680))))) (.fork (.fork (.fork (leaf 4358451) (.fork (leaf 136903762026697) (leaf 1129071441495734758279361364040))) (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 463241732871)))) (.fork (.fork (leaf 125909315919971) (.fork (leaf 4522465) (leaf 54680061))) (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 4407803) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506085) (.fork (leaf 4522389) (leaf 55433817))) (.fork (leaf 110510650499207) (.fork (leaf 435857973953) (leaf 4391281)))) (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 5218911))))) (.fork (.fork (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 62128917192781))) (.fork (leaf 476799378221) (.fork (leaf 141304358985919) (leaf 70927023808625)))) (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 440690401997) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 38655893521)))))) (.fork (.fork (.fork (.fork (leaf 114912858317003) (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232))) (.fork (leaf 48185458718) (.fork (leaf 55024167) (leaf 137997233119291)))) (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 58384727) (leaf 140204578398331))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)) (.fork (leaf 61029808365607) (leaf 452771472107))))) (.fork (.fork (.fork (leaf 53002939) (.fork (leaf 121510062301381) (leaf 467805692693))) (.fork (.fork (leaf 141304358969537) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 460288582399)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 681) (leaf 62128917192783))) (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (leaf 55777923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43085619283) (.fork (leaf 66524279119913) (leaf 53746059))) (.fork (leaf 54428711542787) (.fork (leaf 4424141) (leaf 138005152948451)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 4555265) (leaf 4473289))) (.fork (.fork (leaf 16223910910703919227) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 133606032564323))))) (.fork (.fork (.fork (leaf 132505178579089) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 4440517)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 66528306044981))) (.fork (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698)) (.fork (leaf 80823165411331) (leaf 62129856897103)))))) (.fork (.fork (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 56498907))) (.fork (leaf 140200551833775) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 54483429) (leaf 114912858316945))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 131403384971311))))) (.fork (.fork (.fork (leaf 140204578693311) (.fork (leaf 70926889590897) (leaf 85216110813211))) (.fork (leaf 16084264681195659291) (.fork (leaf 136904835899593) (leaf 55990941)))) (.fork (.fork (leaf 44025258081) (.fork (leaf 112711552966797) (leaf 442032743119))) (.fork (.fork (leaf 57826173) (leaf 134702322065461)) (.fork (leaf 121506840682651) (leaf 466194883345))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954))) (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 4276531) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 16512158879041937563) (leaf 139104127590573))) (.fork (leaf 102814874558491) (.fork (leaf 4456929) (leaf 72020360470531)))) (.fork (.fork (leaf 138004481400955) (.fork (leaf 4243757) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 4555189) (leaf 53188935)))))) (.fork (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 26941055115281))) (.fork (leaf 120406925860891) (.fork (leaf 16512123694669062235) (leaf 56335047)))) (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))))) (.fork (.fork (.fork (leaf 141304358985967) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 43354087511) (leaf 440556167885)) (.fork (leaf 29140078338053) (leaf 4538829)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 123708011454621) (leaf 472235418401))) (.fork (.fork (leaf 4440499) (leaf 51132995575837)) (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 47782756376) (leaf 133606166782051))) (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 58384719)))) (.fork (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 4473299))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 123709890863261)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4538781) (leaf 467671458581))) (.fork (.fork (leaf 141304358969585) (leaf 26941189365801)) (.fork (leaf 136905775325399) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679))) (.fork (leaf 96216999387271) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 4465183) (leaf 118210990497927))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 132504104607917) (leaf 16476112489837125755))) (.fork (leaf 56695539) (.fork (leaf 127008962797667) (leaf 54712833)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391293) (leaf 42280214599)) (.fork (leaf 67627683438643) (leaf 136904298930391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 1188499817268455151218130681952))) (.fork (leaf 123709085573325) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (leaf 478275953455) (.fork (leaf 7147429601283) (leaf 119311441666247))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 43891023967) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 441898509007) (leaf 57809787))) (.fork (leaf 39058595863) (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403)))) (.fork (.fork (leaf 88521223397525) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 137996964552763)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 58384753) (leaf 139105067032699))) (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 40266702889))) (.fork (.fork (leaf 139103322218709) (leaf 911196409186092210183895384112)) (.fork (leaf 4440477) (leaf 57072417))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 70926621089889) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 140204444672215)))) (.fork (.fork (leaf 4489633) (.fork (leaf 57990033) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 140202833862863) (leaf 438945358537))) (.fork (leaf 4489713) (.fork (leaf 67626072694811) (leaf 127008827564131)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4227369) (leaf 123709085556937))) (.fork (.fork (leaf 4440571) (leaf 4555237)) (.fork (leaf 454113813233) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 141304224686305) (leaf 136903762043093))) (.fork (leaf 461630923525) (.fork (leaf 58219437) (leaf 70927023808609)))) (.fork (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 85221748859011))) (.fork (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414)) (.fork (leaf 139104664461493) (leaf 577)))))) (.fork (.fork (.fork (.fork (leaf 141303956119769) (.fork (leaf 4563499) (leaf 4407755))) (.fork (leaf 112706183602251) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 64328745918563) (leaf 46734412161093))) (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331))))) (.fork (.fork (.fork (leaf 58384737) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (.fork (leaf 125908377215173) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797)))) (.fork (.fork (leaf 4505991) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (.fork (leaf 86322064891931) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 46173003905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 443777786579) (.fork (leaf 58039191) (leaf 4268551))) (.fork (leaf 4555261) (.fork (leaf 66528037642313) (leaf 643)))) (.fork (.fork (leaf 53762445) (.fork (leaf 54429248413699) (leaf 4440525))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 4465183) (leaf 464584073995))))) (.fork (.fork (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 62129454243913) (leaf 633))) (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 132507057823917)))) (.fork (.fork (leaf 56515293) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 16079760531812474907) (leaf 657))) (.fork (.fork (leaf 4587999) (leaf 53975463)) (.fork (leaf 1030033818471898054197563752480) (leaf 473711993635)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 109410601984131) (leaf 56924943))) (.fork (.fork (leaf 4489665) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,868114404279976009485094939,15575365796859936,127596536662731886639,3961659608259595000986059673649,127596536630518583352,116292382422731106390073,8451416384296620163979120700,8451416384296690532723298390,559878120757257931113495510918467702,126803903128046243968,122368679916897112200,4001278522268382470115626193033,4476666848432088471460022194314,36775956619,38923702412,40534511757,43219193998,44830003343,45366939792,49125494929,52884050066,53420986515,53957922964,54494859413,55568732310,56105668759,56642605208,57179541657,57716478106,58253414555,59327287452,59864223901,60401160350,62548906143,64159715488,64696651937,66307461282,66844397731,68992143524,7906480082940103114029633702,7933077041267435314578821287,7959673704446862335775183016,1895449268393,1901354979498,1907260625067,69233787912823995730329813979326,127989809984170758336,70363060031578063471875343061194,15624128417435865,15575371702440154,1038482444534174224814301,8507328170868614942659023096,8451416384314775299976958211,303476245283290184458277161,7986183889217800907299852589,65443329056519850101964758159665,1761687081266,146848911667,120540664117,1439801270833192475938840372119165069064391943890276669,146312696126,170726461759,150605435200,123761889602,148996395331,145238757700,133428187462,146312433991,149531693384,121467850038112489802,4375833734931270198132414435167456825677,118260847290719539535,103009051139467647226192,121467608145554379094,121503834853592469848,244597424051107799771622916636940865894,252573684006177816238196290913606439290,8153984033592630577723019645,4482700129461215894136961126892461298047,89161234958923429303961611988374793111188594626950,4646865466015383120349840965525550502304,36843219267795283437526053253410181027303890,265865153430275555696232120871325012457,148461097450,146850484715,751370059667469389577803612252998114779518544516747759,145775432176,401409288372005733704682941625453713206841864731111790562895889617329750766918794580479]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 857870106129329609109552817121331799123872279127516654475727540444302489942998040587449229334368209772068193809964347468926769756895885979042797793729824791024949527414566815899601406421627992476224820862575069531185978793823657631993479130750195244076271693363719816066506628614490287636007603836226289557410323651741663030823548887138672443247284931764483226562060082250336497132331096585274685800718287860131950638104822801746137116266461660244016854217883060972420480097383345891407221687683460393185827739857491701827860846712090938613414136694308085565449004515027577456271990340563472593776526679241125727079475818573385861936571925935425301862301335360191566762333349823446000240253492730917739501734488415117143357817944523894628419312239679486086072238590613700744060181402247275050276605977851830901702561547803898269348168598332971848356050777873406760030462765684426274474278082572269868476191199897436906308260282330075253923789039806331347488756978233223792394924598234140211778045591455171834454541002464346548511952431988344705632799601869002933476286076608094444967938121682793437248203396943462275132200716541331836174514929818309471655451735272339821036539189119427034423286756240112023956068946229547121193194424151276627403545079424655479418236779614269253221146592753745527634106044758437538281260164615205065097027783742938784190624151917994932522289716245410167946969674290918373513491271322926509306543651769330230718612619903455744054800156431515199576293723966346323852659869475670970258950114036519699948678810006035680249134127219438749774114881912193974919404073758711689106522358413235605661793282280916094509744232335644872900693682151175642747455210911089877204924463655043662386200238909850294375506371158143329171180954120411242057408668297408659382864637752839873223877555360145723388137676359131189153052008143280622634396059024598132467797102497907042592380182974301881779215311917259896917232165290064299822651284244385903735641125418416553617093806831473339406684216573007309320588216525514672580104762855412926982900166088855708675511726962061241902149640476940490912950080734536693075161881698794501743845921323371038802245734831844567071556088015626000883617095918676861050541365774659117968741127383546171466644532422735122053275833607495807463694169200486440533522660978076847333137721462502553974326816662153743776170974217808885119696632410618110962209474734376789889591791936740971146674158730373102100818778401229193057637489311067275431774457701719771000882525200709955450173571751278293392639898558209043164506395707449727812028619923725938916707117100270577131160010672894266101289375455008629257563605915447887283826776263642074790587589689472110435668241833324508643998074193716344430051477984180467053181638608156244591622594776092396792212016522772823383321430024778856459103478676484567988895199743816469938191494862493939242470081842388441070481010974736957160748510449734800914159220193114589877541493608072528136995021119430363493946868211179008994386676981475266990099392651372507905917430698779025513124845628095268141929982941638675204138487496637733290563982867848577674505981202124377811918499220522)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3644632100508856551023087981078,15324652449206813,1797660381728,15320253865824802,311057201673539447808240220712296157749,148997968438,133427401274,1846523040315,121503641340619854398,1834710438463,3387146614605033934805225116235,15223485031092812,337644682622688423273093138116352283213,121467801659600867918,15421421283807824,123125328636371276374,15131114779873879,8318411522332272346358092382,119089606531404501599,126764729727234609760,4721985020816235739213540194724495856234,730416145139295392617681729139864373028979547398476395,70581075010332554258768285504111,567179788214572678761046820105851515,147386045052,3693336544184603262,4615343940339763719919879950975,123954087878666982018,15025548778312323,5070913132336882697309108834959,147386438291,122296565148254540439,127161046494980149913,1051739115552189626389146,8398524109233535368553403036,126372767029025149598,8371927150906203168004215455,305740289611161949215212099532488086178,38682441475266792854423040603865357403099820,128386126751916298943,8451413137669663191098036930,125911339716,38944454999495923014058473184826059,1041729071504341245629134,121503834854666343120,126764681347112178385,123918058929422537427,4971874301383395579727426818772,124314230557874655957,8451413137669733559842214615,244591987909763624186192053007472300760,121936281575574475481,150607008474,127161042247548441307,3367337155829698736964179202780,68800059097207241285037682954974,90989004122520579011160741663113041916900956967647,285804384960600707011213509683399037673,69235813985132034476676201386731,20402606831,1870148244208,41945271053836209382297112546185970,70581075010332608579074835452664,225985960004830868458990729612585734905,15623750214062844,69235813991036703948119510979336,4736615763168766612058005986942802563850,536111811079938383627946955227894541,133427139342,69235815202176403069772645077776,69235818830280045900932190638867,147387618079,297765327136073585753056527721607205666,14590089022247715,297767761025218769955777777254577214246,15623756119839527,121900248380509000488,4446932103659464068746516370218,329669233399475295934678516137870136110,329669233399454743752807036890757108530,148457952051,249914985150582943811691784691282252603,1038482426519775446143811,297762730957926503398663511738679300932,24015571421208787734643801228251976,36997412994932236559293698757727052,1798197318477,314843287451682364179987028236702886542369755992,122296560900822831961,4646336825053666954309271387596708221805,1845984662402,1038482372476579113145219,196739374185455023465907422772568724356,1845986104197,1857798706054,140938351498,42269611266746657269405941041075084,117432079554097222541,1031694024579704590013328,188762951406608727174109169737261257617,1393956765705762571727413052665206011335576,36843219267795362675362925625846765180785575,30506011840789485154589468643824561,64987088914678026340640730747826,3070233959825051595828614075315,8451637450077511537241461687,14836409692427192,4991683760158820886944415486907,111273192484504558736316,128386078372599272385,67037232481264139153659410846680,66819355034349912225277164983257,4510083409716297937651221604931727365082,4583190949484468310660930993247146316767,90882393282210931713738317681361958626345085469178243219780066691093475,15276268031677414,93025709042247911852785897329018075671509904937365082066430128151434218,91219392615548818986543207318187760416376216261054863710196186264736748,546815327858062118234098075271533559,8345251977951424170941322239]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 966239340107470796645610033423396706093307106541567750464841461672527554102279797136302780258505166978665863539381512973907717149272113995024774864844384733468210492623089387672353145098930975699365757974333283293691585705932054556162214131198977192140643165189448649178660397838373235093797984148151092513345473936054181648311960928992180514565235588345604330521090053146622978509279858253706917464558897857662437597342535643863169219293477339554811890301206285707478601866205414843472159568542472900203207106446815718230990241727464196393006248765144264276636050001110896161417958053167266481176714081342215857642862424952393328916608069664497003665196324681029660804121702161593736181353382554665308903237529138449266555887428806505645864479567450241416700018113490970397966166793263943604402674321901304851071766689891132121536706810055647318905718842255993122965765242217846805059703690260047243437132879297307881631405513466411460365832774895066722518205926349720482538289433038486862137134003986763389906474742208544424455581079440485066451012243973771665764502886609171138246592770880869250324143749534934751196417249596399899700398993452576515685936175100615268078590021824342992085857431149208206537210887117300126096530546358953882533665611695579533466768094554466554100288518123040876288424038730931900878258666691762573889745754922907965176126849736740859036860417245123250402885850847997374287056708194922662801534874856038589353897960096308795788627069921662649911807484510712125767226012080289889751562180183844664052086796410161478672427194206197452596363675560666908822807480421973260919403661103442631656210568223429324458264026500855288332191354262229327023944246381744024062355601505689915027520394745214037681372781898196522589101497392849467628737480447917100287979857357724274306547359587458110659606553874636365630814898965246445425281137706469246077362264992106952162601079437370932747851326248703609335878748735087356368874752210527867524693808515506174614032209584577056764792995954020657777151803577740163051861032844520867422981816453124367840571088860323143316604410752879643553770914955857963118941503988406453387206572208471024271013810295627894924246395378479682257870085330274235152151138760952214270749777642720076388319079526413209371919465449439464707978575110367353593223251162139242839930476797079569962294171477405573962998694648088702368997676259022221693868383676291870193866755409082839798195046749149228548076409828290217372946788720788371720508627204338483273703250175803761605433874769808981255087624830184684854497696531777583834456283913404387614251227538448562253494657574513073601850801542651000813210061755266725408565503183600379847190406780596854785274876068546055447174715695673171039708925732459876273685765014919094782471629489384347610702264698029178901636764624372682689359685561040181549091246712029532983393633405799868780186234574826461232723329610647409035891283453220029410429057392957362909022524222636898439615664686611146298361114308598530370009733670003020444812633771053508145039566933574454118628371707484754067863696870781581173751746527499348839470039882525903954370124186563325552261959254448484836545676235182413928864004200384919737664427536449455065456113741309734058325979573122300727481828195199663302620403914682044424524423558045572580273293723937831124724895925406165301336239220321962688111163964408448135265783456)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4575714142308998702820921644041,135574623250,91502472055555396429015659028363410131838739790896676386845449726825493,148459983894,123918058931033347096,4912455596463784758257938600985,303472702211391326654403614,303467979844908465599124515,69235813991036703948121926898724,38682441475266792854423040459743572257477670,2931588308253025844315112641576,29857420400348812579478538015904809,30506536735829361033118351235912746,37970849813664483375029323816408108,29857420399141067405525622757692461,24015403004543931401038843736167470,38433018487753313394195782588405443281425455,297767842154857184562459473043582358576,3961659608259324778411347678258,4912437462133768681051288769587,4516285764802221305012859180084,3307908780684086572792722691126,3644650234838908665829292250168,3248480404358026903089244673081,3644650234838872628229737813050,3644650234838908665822849799227,3723869935610413541557664486460,3367337155829698736967937299517,3486193907448908483642564023358,4120135273887592216790255014975,4991683760158784831759117456448,4991683760158820886948710454337,288462110706147077643479683010251002946,3723878398533908756920509666371,4516285765982939033117445461060,4516285765982939033116906624070,4753999269073784576075503768647,4753999269073820604872522732616,4753999269073820613670763238473,4635142516864261006841076126794,3723878398533872701730916668492,3961620920271913868842934473805,3961659608259595000986596676686,4575694797429831507103957062736,4753999269073820613668615754833,4753999269073820613670764811346,4912455596463820795857493038163,3367337155829644687171580990550,4753961791930654664802059719768,40242826342706877899512577476957273,11107018054345552226680508951688139331301643356,10883939814321707678706251463424657362205643869,8451637450077511537240413281,1810011362402,1810548298851,1834173502564,1881960846437,1894310384742,44785719597174923942692205560665191,44947978874004137306083783570953320,44461379309302662587322272380753001,44785977091124784314196519618745450,44786076203709068153779755927016555,4736716538984698386314485026486460224620,578212002633638396551788109022762093,42513000181990477314493308056507502,578212081861802091551879200240178287,43486734183713736334517103643923568,4736724327786591513479189408769348867185,356253467677401254324693241615473316978,146312172659,146312369268,44217812128272677170821682524656758,44217990394058842542234905365320824,44218069622222537542325996582737018,44218049870799285927118155486925948,44218168734806821381909232891008126,64987084078974747873327938901123,118260847289645667461,139866051718,346284257709014385277914688663370732680,145238627465,43893293574614250444038526504080523,43893650181148394655126076870431885,359576944572955039761373216648038552719,45515886342906384077954306606961809,43567685481380364176538565123380371,147386373268,44542588175880964269109152603313302,148459918487,148458935448,44866651141003547727387346268787866,44867027501375695995801217406473372,44867086978116139380684467528078494,148998493343,45029286778204909359192795416761505,140940973218,42594209048568778996280188279067812,4482841781572202090898263411151802995877,125539552712201344167,126332283006326477992,69235813992955435547764557419691,304718471401318169707123377608368407780176008365,558093268712135992523297119877665967,127989809983096886448,8615846824533484254498002097,118693294010553799858,123125280256248845494,2480176932285131734842653132977155543620942896927929,36843219267795729181776880734129774940722365,554523564621892117937061686239761599,554523564621893003380777224298435777,37202557447264359055945085551459665806038212,124710789224084608199,125539504332078912713,4586521565243464228630873813984763253964,125539552713275217102,4601143073207005451210001295472451392721,4586521565253371375722615702271308928212,127125013299914675414,127989761602974454999,4362538939895184885602001949324589765852,7938768968997167688187647199,119053577583770801377,119089610778836276451,120710959421247788260,7991968198422224904444122343,4453598765664926688139461968050586981609,298786750894781312776087301023970678516867601645,3049092192575986951805936803254530428998895,2967424424514961720574726897470906058249458,2989202495997901782236382872346539223782645,3010980567480841843898038847222172389315832,3021869603222311874728866834659988972082427,4476666850645913939685159310589,366884128112706469727761943774568813823,27422946894268903300566948704785665,304413576891686011279253352534727824644,3961699507091521096030601090310,297767842154864438117377160818630595847,297767842154864438560189097180766672136,38782482959815115313539482408293642,40729594281769217737377141439010059,4912454387537766925862673224973,3016409130152912936394855333744603726451983,3005544026357473576047363135114132470994193,3049100169323353699370675084865398802060563,2983765954874533514385707160238499305461013,2940209811908653391062395210487232974394647,2853042352466778826667104043907208446285081,38803229741518084215638617454737763683702043,2918412455503597612644984853413215176398109,2967408469316297797656129390274429104002336,362234994638955640049776236956856423715,2967432401262328468139465179081774431311142,2814930727371633718759206087874850406602025,3054520755248058044302753289776961766135084,2891159294473986312073595172158340036367663,2923821084786334027067485962253016234267954,3021877579969678622293605116270857345144117,2858492187249576219581111209844890288067896,11196286364036318803414549840971011408506787130,1439801270833192471286136708969325537643461690304369979,730416145139295399929084812394907570286338637953078589,2447661063330048512720323292452462393123468067575113,528804409456555926211287964400588114,227086119302066997854919986271285718842228161584893632498242980761323626927475,69909253375505328485190044751222,8533844406189608695457748344,121899958107828458873,20455315400411339276779907764991913097481377707787916675,69691375927705657841269740213637,8207183557138646914501285254,4391782118091440424963233136529513747849,1807661689774316348168214275873845123880332,294816733641491241712780483535047406038317897101,294816711861425916779041456481378074230758938000,1051738321682768973370776,568949567110239497726448377653204378,8151553195445514046972728732,4601143073207005451210001302069521159584,69909257002875334939249959605666,8615847119681389467405227427,68344497162750221343874805241254,29856974733472189069246165476152744,317876058045839865010221306329915910777189340585,93281828535585842930835233972344762162909457838394470193419840376640941,565232676908339335781865885956937161,2463369351082058035732704678129080390805479873418705,294727530660697443936843255392368363638593000916,19784816082871082288659580152102917457211040490095482325,294816869754438253645445808065645000018681239000,1051739150345117590459866,8534839054684247048303482334,1051739150345100408493536,536331471165347983835383557687186914,857411727762561820071517073124362265464420627433651456664096019941,20586999988186811109953939540583204061209001897178011110,1017796322570415817121887926671541647163846713623549415,572681550304903623136531133438465521,302800885030518934490425875743902335055289292276,770189748149241345013522113320034469276991262725966089420784965114,70580908382810644895949970019837,40242836246231324307301269732038142,40242687687381390667784777257948671]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 15791280206534437979025894689508284133936717650132253179428750402416022709617737775555683686673475355821639614771042085646337143485917568394383187241892051545911528782479569877570860244388727594576636604774043739859005976308366766839304213257596775570467942866592356365291108790904204837507176246457299001050253420927173455940221838687373940740206515563324907809012200746724739413054156446096803711879609966914520211128534406136480523517727727924932343636998569741918608629253920155632413022078971431482599301395391101806125198119478976166689886122383655002396714899330313182579637642521305958614454917628841707532969829975979199297105883318100258599083685045486310333250990159516701392540794752814497599404669212855509105634388049719472726847865353081732034737213392394828999261244492557794314967194988799100215577975885739628683169015076428769378858884412988047649571821799839180224841934437921356852857409944260446886383357603725156562829982108379997133650123210058912044132657942782152998026882289529650735621710149021254621013372025949530492012893568965169019916361179277802537376323295931212800531725213573924652188303180806510536184973770537793944491710146088444396384756580047182890064383852887969286168654815782857984482882902073382469049123554210052952667772304647667627245145295093475331244286034229584611984433343937311017253274373245196384985507681560144078309941441727628608857990249767029585168337128378019264194841868470858181824751386960361924764453786449899392141086995183867008736546209176071042641387557425819915526095855877385357675282554397127107702174730491501311630327662207022770977834679015466664565259150497331577307305219656379562233540842249455170797071786377388191467070018601326572763413218212924717091433438012331446672245017846239167103958834977111147401698280130656359326931154491122281913557212631870390168952076980506830121389015008144149017006552209235419993553015968299026838372477789002756751785047538373206539218696892856317639615525120931924675131009164522564102005972948977758345664726678569603142454639598820311020356560084122109036297924056773544847679375498719089775968575519754650688368557888020553053900299790986093509655587496265956542946075109733030313597897959455532209385114225852851803691641093618843815680482628749104267073512466905318550468168281447029791531971756611003413606887108553022762687609445732506330450800791607425400354474620107712144406810938611279168252842453657109059126754517224445229291434729140712326210896113613260463372634535362416979367003680990412007149406043756325714385300497829836438742196575052367840081207558932740813332559726951033136572971159108402485633062893821162090485771724618386064675212067294555550022905577360426968112925028190732181484415710632672802625099906819417030308977690509648947904359371649126831291919539351162006012189547297025203230870357362691530248821961060126457139749266131435737290178254712483666736870002924052969253586699874727064667725876404947565027277845828521419996946657855741463576861946766028717135209442251817831754463688504119017392714164675030388556671353025328363845867506825791431269019070578748710605698379528632584832465353073469457244833120931733259169713080405979765787632873717564034718904676881621242255957144196890054100017444823523877221824866635311642123254354171258683487040852283066188669311305919571418236032903460723893621466073572912487948211614711080124433184077698505323028044915854625169000716221209743233688381121841772325579320484496719493332360835614536382650913922774201139004287206889497038558341093821600123567647071182829664004816816473622313615136196106154891748852743251240245488296623845466284534515438719835196231822475441)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [40242687687381390667784776989447680,559878120758468183801602772959041030,32535322462355480378041288624576007,366887455121130308600791643515655132681,2989207147565264664949718650439538203858445,38944752140164938215969236926338575,49976367809808070969136197477335489935779616378064911749229311065808564924492912146,294816733641491566429409398266485777799657395734,559878120776602071095822210579633687,8425041082045989695397926425,565394975812547989158280073147684380,38944762012252738395126713922524702,3010980567156293577258751758876491555903008,8424816769656296485252339233,658560318515705160008296009703722559315198462221194790,1038482426519775445095977,1388517565720675346456196644174247984371249,1041729107541934894618171,534546619115390933992235931892717119,1048517509358860717889088,69909257002875335211928843458114,2415424210763712664900197061250953437433021163738692,576495772315336434556851234006439493,8507248038050211569595913800,8507248038050141200851736138,29856826167367962137818616701556301,69909253375505382526183864833616,27585225986601521151303505958016594,329669314529093158654852810641228863061,69909260629505039838295317288541,8533844848983537250785597023,297767842154857184562441458645072877155,13756446302973850463474716114629110561622202650696199542374,570911811031784087508575155484431975,51427535058807914099621279434855414855743329600947376201012840,266530984253911661549220007126994261609,317876188716927786628864215040127484164979463789,38803181886794910105484822425181280501864048,570911811031784087796875900380321393,38803245692984348953718776664379713098782322,317876188716927786628864213859229603277596169844,38803245692984348953716414922621553858745976,2967432401262328474184094277154920304842361,570911811031785120832488057880516221,570911811031784087796805531636143745,4446990141692481774895867893381,70581019604872646303198287337095,343615903852027070285589522295644034697,6060115265792191829460941916840177817661879248121445675634000987741528845817483,175401517386083552689561918865833988542398756394637,297762730888598233683335595109912680078,38803229741518044597930287319503132826179216,64551319513739737081937863480979,36429545106256601099439160871491220,4753999269073820604871717426840,70582531942292550267727252756121,362234994718233369408034506071582578331,20179921358688810096661444559119921171994501206994163361,2967429076082324603288062675563905038325410,757343214718162339792506092133307110483648857649288870,36707044506083740391651230061104759637644973,2480176932100016133152280016235449689840761633347246,3021869602897763608088399082635996689438384,362231911494812392124038972763471189691,493071807902209073531272196386977030584209420305074234480430241388851595417278,94017303240874187623720959104145949752459698901946896305788609,8615833542823565050775148237,200234333436561031715910377844959463587866887591632,7991961705168310958681954001,8451637450077722649916708600,69909260629505039908664060516091,5387824571549370783819202303740,24015403003335005581428613681813245,21128776455212704678148909593861314314544739547270780674,169727697494862466806919776173929109353909169827260013844230,8533844848983805534307718934,8609084113712498059213714584034211316054890271,32453915510864815857366645963200288,29856974723800339592255804840253218,37484091779335958738682413620369190,27585225986602111447105068570646311,9278160920829299200997259317290246734321030954,40242836246231324739686424162866987,2967430406040942752696154964602677319800620,8507037007568299095548761901,1017796322570415815792254203466390226587223114773534510,174754417553949115548774891845488757754642878511457828738864,38803245693227757678416944285591501492623153,38944762048520955777469957113124658,3971621164245460279932369246003,578198365717096877491844785788262196,8615837084598515163938789173,92410168423583638778491075235531626676686739616450558042707766,554506273035526762797588609878529848,49983657283675838880373373811441101767972250783447189385158371314025407831842330426,367550121552175152984178522314863155004,3420604459518038910673880265505108747215226259131640234560513196480924125122759366392518467,2510084923373220425679951425082609582053188,6277859095411165738428906736566172373154893040637814347589,13364112482025311994312601148992771479673917780395671000910,94225426668936237932272411715735303750939764700544751817183437854447440,94845505442280702647549753062736755256433419022263184984248820890179411,559878120757253355600389289494288224,10842279951437062017189678097588258457815247852471195109718031964028,11538328379183932173021230061810017721422945123634199391914493581193,4601143073355558255924246935057416066955,570896480361783624690214555511232398,297767842768886324823196555219233150863,5467052735244370857320381159312,29856945022911246220119567628670866,297767274564311812705121484557294507924,244591987919657471765626453498810242965,244591987919657471765626490882205587350,4736722380605930410362078749169836005272,96058703042303854554314384578069727715683417198306033136151959858943902,2504645057800341886315318076258040196667297,1860289495727919679305041315231177668272541270738714895247201242462617388573628352,32453915510862602248077800548440049,8377999079761506978213355015998521752730959662136779109833224481417992782685717507611115456141309,562238000835905318839208784071819029477104165999350308017686863520078830120843801170379191010952160057342,658570184945358280063666907750563735955801843409786879]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1007477706535709925051408584264502918288878891387860100801344333897820395587124582161373546302199418770134975019310569140516344274577924758502862533381590380217219012790633679739737612465668929016100507948912715352384669153887311469763084493065595917593953847193978416832156031077723243116678340938761195910678734716226061536024444156529680719862506844976857629391549245639749734911889119515260535414928620378376360993869849442659119303572098407567529137691573514266654634814880292260278412187644230693764892581166372105821728569810948280266394406432831357549654603771642479375613933427765602060414322273090159322688463192460076612023558170425043011681095447212545405885105925196725071480835222299626109060673405331958439794789081601456149765425506566393296957681374637727387455774201406575483893436395480838935375614151044513080809819989054885477352950951840737821103021203532847467178089228358065423859767167454272876365308529316383698777457321182840452744090186935865536906735528528300835018731573929760355128487199288901599422965896556628522105039993677697975577748016908152737160501806318681710867950471312076109173467720129635918490103085143406603151620187471792944809421860856395963054727666772262319081335607960255573239724137084218865540902366678825066828129928641988428876095970741094552638937386715164956173719660285343255571769544713610472762981659532415510019394752161063648286643837648732246554170786995705795818767637851157922319679060154077930089553629108650820289240460822730297633802570024775225212914729779129804543066761565622616583929464321777345288559066459105201833200228780203538927877396078172495048252408177157753309660102764835529729926841368218802081580915631752068644568175987368164324308085390843918930754279581764320473857197472341968434070277326275233858565577101435631112081179691751498513660166467241868267132206868461249504299207316984966411366497315407780142656907669376489285275663217687055211208839709776688988881142692637942462822624810972269059564117844411955256174868992373005450594939297158334835985631626097278718439525344668069570127893211326257453141843152696399288642670565562803440845800744818759943802601119251834476327444893807841498167919491646428849487929626953767939217387936571393413766033472470225218396818929496822669740646476718578524510359056875608302174405892102874977377476853041192917970069231234322861195974045244628913362585879568738545125945135780788787894707953445203285301415370490900284697702089138674317507846181118810146681193131269834336626317248053732337897428667960437218380482302337292124429143717604397896884891281022358420300464822311164161467407499004314545150887788703282965676224694018304043351921847844815719758038597866792417222588718593397981481787372065887233987496963229386852441582133930711005093923140708008276846265260515132830408766470270736707534933731868991818164571287364569093332761021932365755459691273907007896535836978107854486659154048523402573124533005832727506381192183486795007354188200142726382468488083348252058081822671726394785942512677403488269197846748295065295599603192692037042996327001221213898967004142411840256231162262137749888849104284522824417465269332590386724708677726914399322253241590921358983732093756111730045434925324003886536571803720263646706513141413308039878573084064671296240726282105470381077186430645420485663348906191652739719962738302813965294381039920)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [90988691901198763840966729332229237421823895902363,29856974723800339790471362243762333,3367343201196612512266693286068,37731153533728656091813899410721626743996683292778178248035528618387872991126664211118326937979930951730491136201,93547300988429537395477800245157857901844151507148,67572543210183723008169382448263792603837827356076784787700223856750817432032603038655303781465353510910813316972149840163,553554273960585478608117404832798973796813467880649837045888498131563189769592638055440503043659931677538630085927938702809521,67572543208079282047695157089720032791002859240299519462502607510258670166854131979450626241292553273361886578295525448140,67572543208079282038733170217365427208669082510339571607323207873905269353194722670013634867420961119694384879773044283879,96297331598221412032064583303779872725847300872648136350508992667724884725152921373302280346788435963431181996303341117586632212274352307367205994032460285975039]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 25774013413441346842011595967807494969278510380222971998203947300959748932062386433398019838779545165153168532177578651919160048237331336259108191249074180808228422749768458213481955335146691892641662530058713174267234910487533847858055915685745017946739646012771674528581097305227935032429178892745707295148198444795802647392734240307148659236535230333432792504311025418233996604674130077553221350920327938393923525222369714984798947875461099922205472879995768261726331551587943685440296583560937640012292646987656464817175386208795645680869920452611094214989928520882510401562083841167485263573134561183724848212571071509227848218748643046504933792158151606592558907305283459766643751115476405351493823843034595456480569230831893775164932677327824694226857911919384002035710434421057502131920380551655295475566630041474553968242811579484317627751264495235894220366552747262729131845645740415863380690950564590828192044948857084523078463690659709741748937306001859814540529108864109383650348599509401477816817818876714062027691926820793841143196391537442030775625652099460079870841093150806560454881225493493476838015906184029422250071342985109296456212062847663897085264381444100398687395052327446362338447194351983310396258801737028523877728800053710401403607200237008791207396505178262914583856663428938711110378934575564737398212037731584251098970468868716422831708196024664634658252538638046532712689655212515877007946422964445876158105011143633722051328670138116831604914324349106056570466312364677226946197641712112811178677688931189286587300566877112633310232196134853641128640253935968685389658254784424531035460602002350462923934312232063920089913178624696178154694519977585761667459678559697097380269271700136392982347663405944213530189398077760816687003117381256668456909938273390006963309770912957899988197075653017326686990660671772373538911473722209015120173728390056189574413293589556430324240751907309004480253094152009448511260212248674860253516364517979500661873310352093801693334715009578230119196716943027118511988215240363032339413315955679322695314922451935013549886184783766818941725304060377314455645918743693569970600783918736822149883361387537934948629185698170600106497724524198064539347072992401669779674907130228484012160963291671771800493138591871356582372214419201837172295143003489563149885409131871461606722753143100450975438581185302857864559250826839087222552613326097980111260720547907578508323065411569166792309922615528838342087304218363548139752972661165722993104018471797619582873810450466723445678082365438547718354215369880184409653817688903077836653133065798866045794333986471997135018773894321719914327376033683799975895202474191434198746410638995775179896778980194478470841201495171246716681254407090686128248636366313460294118817094103035118355020)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [317876188716927786628864217696602745967230753297,2931567749430542671314674817646,2439314162932590058354257566241443509443186,38803245692984348953718776376078966323583608,40242836246230734317731287641004665,367550365178822037176870511019734178426,15603919843753883307112562222089953884058176661347145662911967569825441911632379878029,1047463881906986055880298204612326633897322799689870644078473460162654049200810963343365105697827648056001120279186,5497676998130449105803980274564481545045735747806950456181400937763876297800822166469337523772572371410609543796542773907,5588459220406941985909071182955212431252639467086102845304353805767258440762351739718035993223827217047028014686209677972,45037000260215130383609215142236215955218454604527065798536976273600465081562871526087384376278251939502343704590561600182933,44706472275820006084133257488219830435304252263044925188894651875963262185944715853174789771058394297078548098578049921030806,45615424232906597907692141036764890615068308702120811865411043969465570148894643953684424935413002813743986015112457038699159,88496438002166604367281838794398777718338864674373986244979621013592728,5457329343785341159090606537501934484509334094793993838793421885317928678706809022803249315127570217794423556734468594329,5568285393234388012552384314423938900984438640579624536610364279544284631215345167884991888901326140238935021155172588186,5659067615510880892657475222814669787191342359858776925733317147547666774176874741133690358352580985875353492044839492251,96058703042302358829685936526307784122294083715125074978588141407017628,776974380604567930838257327560158434130687584702375468292906090933986106013,8497326629963096540156730730896119506908047583362499948385901121078997857618242225695323440890746192917007071960996510,1037271317131926493163401321458813631276707663879796516544929582960397406972999560682610404199690457044399421495970,87876359228822139654998749685126133706573752089495862250243063256554147,8664553383749383722326431609763639272758836694036524746157595120973185243245836910337847733496155079906142587524848292,38803229741923663077021279180273104057440933,570911811031785120832593610996783784,28272963882778205114601128186436469010245908616942985019945319237927410345,87876359228822139652004497447397326212845210352655553077914237977860778,20718713071497658477798535931590579575015036114851437227,20850411907040820801563706379236309270482271508164090540,3644646609242095474844290685613,8497326780691825583024230473959268746161201332512751038174858549104975861533302931219405741956247690131981902580652731,35992595757355279197165471778961211963579069,1038482426398829167844030,4391782118101368124384924857611285797568,6060115265792201703291754866205925885247955638395056873311772025638002119252673,36347989610424589054654002088647362,69691383182590831029883487754947,30506536734620435123429530490542788,297767842471780715394705284837880634053,11107018054345552196965109353937325662500133574,11794852010665512724776031919876714806590216574301188758215,80390663881311665040075196497036445228904984976072,92449122852285727835649200568378213325508495383241,2472506591164674526294786343505337370932452396210891,126764632968600558284,69017936546041208619382311557837,27423036036832064224478404014086863,4536115777825355249546074102481,364893450630520635944731459762251274963,2891159294473837759268880926509956562262743,2858492187249576273982920702521973240077017,2923821084786264702425285980942224156891871,4912455596463262281318677256929,20771574463036098654976681659603683,1017796328190263517450811250754072688138334700111502053,51427535058807914099621279434855414852116256994198309324036839,528804409456555926625603736955886312,1037271317140886292351134331930515040087316610100295105972404769048912502522519485569505048774670012355019031026416,4778957787636132016921345912538072904143629823014345644071904447530317360442768402213735514466502861888035590481501252046882446066,28558900521253972311823613499906804,199140794345482287699634967885259408577796373584631,32453915541088109462127916481747704,11247115250914162647683780910465910650196895741791099633777140079356,8533844848983805534306933502,220661827315511249523337508222084193024,570245937181159646894072546156630602135616153365855123070574246222547246631955743198109454312593224013650866087395585295489795,96058703042302358829685936526307784122294083684900896470554284304472836,6446390659661771243301572092989907753467686464249027301447854292970392959163143,779495256955807067967471035936067322195141706887119836987798213533378910989,96058703043910988758002605687385559676444055040403739328542392195324690,96058703042302358829685936526307784122618641892536165394457127597218583,23907765547115901946936268154591300055813757720,64987074407568190938702355208985,12848960475441717924639210000659377071296364965872558775066,6304364204202462793384978589907332815653432069250561881928064816566172274236194,6446390770103232271253457921293777086071517186760005157751602413963526491183908,6364974125831742308790023629700289311490589515365359961938175974173698278136613,570245937191012102962794749159240021479864883784258140039962856561357687805460419340395923077579875031351599304572843493268264,1057835045952515577555342073112976735356025637844611579772092907378521698366399129209248734329665289462356442716976,27720487136205491995040316811323122677811533149282493073793446950629120817,294727873667317304495780719346931110335253420850,95142064858633937793710543665526109064338909407244287483744813177740089,3532999632541342961932277483139325256589015957376471615754912753109023061686406617101343558,1327738125577744043575328456812302820740901588799737922653887345,7282936671016809591081693598049454116393104474101715671935,1013673234705925423270739022056088659669776309294427377783526980162803418150981688746989366933005035622539148237696,1071212344503996972059444141851232078440627863859217384632714806661696480301406746367967363356407349629709111630722,27720473542678684917612229512597764437662793075369617538009197842907896708,69691375927707477293315879181191,1041729053478947349437323,27720689357197657471781052483304202934072500134980613702172536783893535631,130763225647460334165126542041877491445086145217826119947639842096926104469484978987054847123974298077010959248,302755777152102818617428168497092076184977644434,8774372737987156819170244042516017236493392837365556956168513322121591562272264754441024917874779898496578964808637350,6446391101373560488822229392687751260130270035704940730607466014074984789547947,244591987919657471765626453490220309420,11280538137644085665926741493128881300747168591691749170093,362234426345247027546482342635132525487,11419370053895838861995490939502920824040463283,2967427747260402916223941404964564476468149,1652310916052453266335947548120672077939880207224314806,42513168605917153752087133043465148,329669233399483757972621903179025914815,2967430405716394486055687212578685037157313,24309140885626566414948165253199162035877813186,4824305897464897676547041100466569635337929167734449498268392882747674914362935202460897550095017611084298244301569384166700719056,2003697565037834008704012213293834520927185,427146182980294324012444110709641224677508439476770545366727121823315564633551385238482,6446390438671098299556090189758747000121137856645729057826231986035873965775829,427146182987531329589776372923614411240551433717599919408329657075781663634045955840982,130748331338362365294270766080056743077592688497026774368535381525423371622219431347925285629937677604636171228,1631361387635002802742304345586505555779840617553239005,6446391101373537451356692384738413521676223709712580321674796395511199700196320,130748331338362365249452990539751621575849577414427630673983193980605937784626350278358794797108229675921021928,181246631905597228484180724154094885702326861011945,130748331338362365249452990539751622480806666245393023084987561310429863188538453257917570072308330314925710328,39520715114245353007436813854527677275650639515885426600153335874416723527872774505199849390491261989433840348354164159656522382679039]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5545924007561709056584576645122028820577002455392579472437863880437028182990833192879966615180701880734625908826475892689027797877838012694767997585622123675870674634317186750685380918257963476260544791303433475450906187672237048644252515210492850484323595692403225319499861843967198633692144175981339184851557092336071117318743651409691858240350645520428743332317816076897718768121827954219046869721561811340037034090327778188853486289898998706065767670580056625301748731997895703237235498161017225732987068279187163687486264268978950791084332814552291289303799699514014815127330291056902821806580589880438310189479983650678741108102985282483028362702305902733825265381920057098013596532242980253213706412350125093680651877990494805942800203358016617389905102181099410390425518862247560547086191247492806298518593731580680655282875952923169833175001156427773492604377043910213356679768304232926136956535523158326359118243846066077569256720274314502664285583082479946537029636731954761625916099749597392012581497525557948663727222006715973907798629204223627853198235016488105246941770643876023248988768410672022144584433669115257943222796582648584192930781304052151163852846738465316732429650988902111347078175936206149098399996262966680693938406836929823139497706418428711905790285941286093086103932138479624694770037892641574417056534360603422507172573068735857176733938369351928729417759649078341093768353513907198146231704507948435560113030509196108969379317757782146214369549280283516977198886286363909208255800871415496889432520236237827752735198446062951776063636362918902111734345989033038273225551103884320610440170014189534376860407116804805871956936088665121758266026018919951551554653860820386000037476822465874741185744328594505768119085913121829091469966123207735004941016433941687102566029061652977458238733581197674397021828820597883715115753005390773830283169355551495398188006555031538296531675202042138241545000669089866195201689670212931124438076884186324457269173158787296554399785903512338371190354035689598205474325611195512068063710085638721077025845186031716369725423836908199309661404757929005708288985058437531556420769432870014612471443854976355333435028468332218283108214571944046270405853337108936911715228887826263664646378607477936836835110001459330217370357361947972302099549278020891490857673079666866279722713345465940914451436191233069330071611411847473641095274407099875669644079413743632947164430031968383570038505044685459544149674677598554231607186067345244400077050348587149588220680230813519742663843716312507173308635280473535998022161445601493649910881390452468063199334204307319987603214472759568549716407760773589340016725292891214963049466895378754236035804376158779348940878776961497834187127035475571995938904846203437911446380149699720693889382755029724045308011591137662560662049125102599856014668249958185826090969646096268519729978610543916160318701599133341086798622901684746216701160605271984415882464033502256600077892568351368222959642797880891280795199243249251627405420614579883514606079951613403459266745692692052616735254025978382666356419454259698925191381836496107665441017218595414762065766471831818286544299098557111994292054193938467523920004645103712480840676446122713467696357619101642769452836080001)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [304843548375501715119357163431136764543780527121,130748331338362365249452990539751621575849456088084002838364480718010763419897822783239089031883058943688285407,2967432401262328468137103725624361966476512,130748331338362365249452990539751621575849456088084002838364477064167445329122137078321509516856541279655402721,302755962267704508990544910202945856366241225954,8207183557138646914501287139,3383868273422615089163133176683259670522366609109109015929037525196004,2472506591164683164654126553410762443638145026202853,1399649191734169804177278520448147931104536038968980353826528486,3010979238090566973903397581733790868413671,2967423095124686850580085631982524537347304,8262797686615782008771681513,1399649191722197182764263763742223344950088545193500437735644394,27720487136205491995040316811323122677811289760367249253748359583613689067,302755777152102818617428168497092076184977644780,417554255312259725466061817778914490778508702673705638326722758525742574400632854256877,37212286064125713933346910029256391810718958,27720689335805495624838776813936275325041585427865662128087055227705990383,367550689291269701597495466811256315121,297767842768954025997260547760104414453,6446391101373573652859472600053011834979209968186881550796403877144449582734586,24621416663920423534979999540724736159853157627,297767842154857184562405401256725060860,196734181878692968323995854476166864130,3420604763223122963115958923190375777512802232205202167240070034283070041344486314508131591,96069163519595755753330565377563000938286555497345977983299284973493515,4565703445800262721640758341721243401738332811659581327879455059695954904471852169435609095126086601434012513603945955211666889999,8497326630348417752127256405893604282738562548574664900929603931604529953085682601520041650517726593563334528058105113,1037271317134167058124600919298842713245611277265930169480700820444212535219628109955964565938527379875204209679651,8497327081323677926892356995943905487413701068706583240374429648971396484807126548900791838498762656965386414806113580,69610107143991307067814702422034912037453338062263928096275834217689963011073001843360749528243207387114901138310361619758,24309206231140994731761874490338382261711117618,38268557723169253951348029197602374248343430674072043264516297489738193730054569328352098250904496549424037663632283099080579788938557,38433018487753313394195782588405443280936254,126620033833955472321443845514795452570085197929413434074611884822082463470172405263042654969822302476869672272,93547390332982419612670688378171710177963742698835,38268557045999854252004931239819016477365966653574957628100629458178537977025689085771491439031292640884375819216960241208944658324840,8416059992164680461646011235501754689564808865587037299020835393861028147077644440435361526527123861850085830152003032,69610099752506976422154484251208444981626305874688148996362916001869742513402764596279718320445433970196733261684704124381,6277775274271529486026292691883628232864346060318474870239,37971087498152025915750356237786594,242295831823699872919258196420835032868132639003864193458440538911918436999957434034928150981629634815708131677344680509690116380766492001429506212566193687591568835548097100522260843830783]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 130832929748722237491844553014758712754959562440283334593980379036332619117642728565766490386648500740215612073806027563516262779660398087043383968898434396129299536163759844540218843398600291325435552255298033084778980759462011119358563482871341876907933159770773740856400719277634364833786471255976280200283241174317965947179544483560356771116017260899190159575237497041467252597516962668368404391337033239708574536929675020295248038880809628051137695764684723402670108221587177887462082750078455744345112851678507262559370688445509540210804697943777808089948061398241991640628993326112671256193895636079317327161725175781599345692223242902234462931608348025151773375534182244282266419348469219165955526658635081607594732377229620052418596697616797705785842620035973724015515884099589399740472886702200113355439963392358512361967466615835030297110915895415241883134865797988051959529032279210371156443379741370769654606584741066503382032307884530447801847808879162504842351668020943230219487073137276996463388226446445456863025515988240375045657450047123726283307532234735877851280885570816001419301929323869062960705429876706074481667528875843566868572832047979740359882013364434328085628603665871633377135373172591508966360471372982501393225472083314711110872597028945643794236746298607936226345056096482514673216548820844199557314607167599150377220830921620283827010152595395095513053890380271975694393177239200691508926162734261429566712150610198858090360462816958166608715175908126393005005643409391834377322293070667545396541975345336038010282385340798404898832592399901456903300709980569415301203779829120689833344226431125174647149755014511651706119320035397510687182500944581406278501579185405226743057448566688009359279484793755249212854024686897880535404321050676470959006536503312851781170894155385615750697385986476417301242710939216192887245320084369240900632780519232023391470562775122120600509486986912210264659132069122174087166600249444400527740578852856138972532758110852409895133420732406441600523066952380558058656743205539380758443949312261137320385095930333180046932247750839611763949868644816513193950731122594131474794885733511782058713135043564300065495826113064430218124269781206563141526658453080301735163144681408791844665707043153355430139800837398748790159367793132903831318048079187627556147377798229825871092347913155272340420234679097886635954102774688344123427395353118885753244890697811293707418955496122224036884423766301349125923267383575435562031805454262215090049980726089205587924747176150907434633920037912924120706292775095277178465572422992348469111469530335133511968964622997766131156575112392220796820518896629015201067351211245994864368608722373394064283086505647801261295239908954629549009575524103481472208252182183744144425827362837450156191860091136814888205025919469328467078095214965373481913216538033976708040100587246810858936530923425)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [40242836246231324685605844165336788,297767842768886324380366606657610850048,1037271317178961952968157003509991558856980162828363079425810658908793898769444947214392281152932099547919835832165,8416059992164680461098864757442775634243643016223346443339560498320865362993427548314280270389975461638185499668619160,362233777308130038105880238570134937498,52141868039586749904211431978978295943823303381906119426594459501049797234588229532,28272963882778205114637059206242097507114417593229452390200580731978227619,297767842154857184857697454617018769316,297767842154857184562405394659655294885,8609084113712498059210087806575367428530773926,2967432401262328468134889683972356111703975,24309140885626566414948165253271219629915742120,1327737291900170908747220488843642532334540765099931617495981993,786912935803617220611994375157931773202089500227971128077314977737098764202,36348613544293942338454814940209069,69691372300930018442830211555247,784483480643040100697555990275555591283413844341066052643445122508309766064,227088439178517759500323677573267075713250016945783626213824123380905980043185,2918412456315052476086408713612968708612018,23417018484318924731353970279741602692564361139,96058703042303069916597461242974248242005516240004020341721401854631860,8589247504806682855256203189,784483494127949947944839505735528042341566090061394173267129093547316322230,69691375925493147428529279967160,38313243082525698025324901408893797280096185,232516524834174776225477895816315793449845945555510552207872523897787323097018,1882544196037971581743794064423992559035846466156801005072393531429102457104474043,38313243082525698008399644209923057177960380,38313243082525767351176026633343068502335421,227088439178517759500323677573267209512270042739565065885932886290397113982910,229802758305451022305202182212197467883212919686384576499626510532507361976255,232516524834174782653230072852276895617694313540917485495707221114715407228864,1904775371551987708387763943126215073737570393230690393641330925406223773795983297,38313243082525767351178093281168873294503874,786912922321993559973336437132557098811973445233955276477736349686179143619,3383873209935575965869734924924343222862359870530753498121717283921860,28052094519704156841990263229966052752258310081235304087541533478500802501,570911791224741243513593725497483207,24309206231140994810961018652428933074285666248,6364974125737375899576852905089355829425413434524327215583467345230752884301771,27720581496005569709845689836919887950678211149398670378850395881337888718,373681720569855199765779066836766094285358489620091735646905456112909876246500775439604497297687267248983664509710366864725614555,40242836246230734317731287372570588,8378064268888785531102877774731882137235811000720792169051080652154018834611433994547362363711465,124842886163127206729395356397805841821962816138439802385793559957331948752211389108559858,4605889540950494733241932378903716786227389119607334685771716159229805727017797462786702161860818671274926071,4474482927922982342503305538879180324556355072279863704660914762273801575877341172210934428820844354855491965930165682275665158143]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 35640256465802092020041249747568909681939240502296807765102475260962786605034318800156009454891260327188966164179815889417787687708879523293832796847761019558458479530443644439905458874917738912090339512542009433280095230913481599048283577498753360508747344945778977689669794782746861154033898354829903207737361809590743979394115370756609836301417425531183151669510758366665400653587349474783160415247040454806696368784578709693454010025312398991698963177819046520466322462057345174016037141109614942132080877020449039092248279389299495635565475924228704193843936800833806199148029454769011475902289384710317718423467228901352515048074152150406598896899815654674569232244292932727691194799039223631971362353893827874740694751673668413390404401190704327904894911488197122341016891455031143670703700257916706396420506320833647543031595605274421898810400467552524750162858350013661774223233317060111751603072379970942593542837759726421562318024497172044254899115625134457237601208769845924370283304016039597476215214950700738154802514415511930015339392171088967992806450700650013418857673435915755187818931838675146394424914670171813412066227538994563754959534532960898523938375024496401360068468329702296321371930030782737152485167528622721906804560156541811730785718594584303134728522891065790354961371067501287776585705654741965511397474756950789513528728512031961963399138176469737397878376885733999181548860372854780247193877292639580639326389488826777563586547073934398796605968142838822169144642904812792638895358206796320915393483161131193722547310523873953814105986054700900184536503818619804246617078733059622597058747729243417212335377888098663674490138587847226398335505008020585807067662192087684499716468981416365358827639456442769327590682524339116458992832260848960604615538757345851282297903963949979724800555760074144429022393008347519914759037238527476773615495222287714340346292883331763869857592910055696400863820295656491174198588800110946882485398684149117130782785350816019269655946784120252812202426003718697639078382893435522027586601533147915761722652862475237865785600228848130106817935032131690421150788840290911801678259293335819932732477097400615729390293837043108278463170835060875616705801788564335114012738234286468336363365021440449156876205856264124676122069801776089459864071569582520227518375276834647114405594587606129871941060929699608248467800668977588100878577049522722340001059256355377099184854893310273363126189438751209198534397598126359524104700345774704033056983604917691758046469184670513625768532570194496144696347108319669258008579670887818290615642713482993637743791375982827253032287297375331752780727144412229177871192549400203174516743906312318722808306881823112785845751284429819738662916933814165788852983522910940354491276672192517419734264338339366503235144465489081715115092125416438471828666856351503775768052187717540706464962504110417579144572096820959443468436856776549807663917822394332502418683876101)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [562242375604308433645526957836742588438007410969795307080177209225327079335979113070689718483573561991354,126620033829854377212475698156597010894239657869376241391687111503784143583153743389543825113778215269951447227,170880134158404274163000056371296169616690684919009590550720,297767599320549958674641280493946937538,421299992245110934293307667042163161484195199087272797823608660165,32453885830527166613062892896100688,15960489665327437164239867009247024118145685557627441752730038704122002603652584811940145708239049506005463,665272820995212210343093675245118142852968457012020078898013133640267915363265715934133306687244512371160,745903631713613161923161597345582136865347694912467462154412741274964422725751509967844896445022368539097,750383121197968770344276481906719025421590985906936761224212719476892006468111831858606651431565582770650,763821589651035595607621135590129691090320858890344658433612654082674757695192797530891916391195225465307,768301079135391204028736020151266579646564149884813957503412632284602341437553119421653671377738439696860,790698526557169246134310442956951022427780604857160452852412523294240260149354728875462446310454510854621,826534442432014113503229519446046130877726932812914845410812348909660930088237304001556486202800224707038,844452400369436547187689057690593685102700096790792041690012261717371265057678591564603506148973081633247,20742921002624445592308892716753367081845419052391503697825503756212996985364507785088110464728958821908649030614337085088224,70294112171749995631814494549673885530560138698822763272537023789223281725765560030195477388999612996918644324064569696741,8581055893350626359846806313590217800729016248656074617212796840422987631739320990010336754206123440781751477906547176,4676909069105394925903251599885962682858,1037271372231894278185102172356433775319055306238596586959769244258836825192399916535239626092304223721313800397291,126620033831768221596660833590422950342967576564060264643718672385656692863762452263843279046598789299846619628,313497377935075117818117054787744923090966029365073321018931336441641304096009357038615784515890592494519359838279860730107379394147361263,28115397346136213041371114518194268464693090670662435470026587713088822195911922531000872968695,11403541418212291070604549548598822773044355880529733532997301343530829224901405581992633443767314612015101232759769265376504299764425215]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 751020006119259289075446081413842987084855794812171073497008614317320801381320719451759723198554340139616843659459042380210566953219746394105298605895122003959985294855860076012338322027862651924545875744729643498793653996164835881993774258760329905890487764884437188762342779248577723314953528596118309475428699236521529073206344215637463189273658753179614697684165054507499523524936107097627645605566502910488358381401012530263901795161439109119470988778014273579504431217483410055759410069390626125140094253910231230832253531317021569724315223499467246465815847370901780863757424213063992312924932925554343910306990053492198790374234395028335741626374295197950246383893367173479547052022698041750763700387209209173280119636461913736769898118449105064068925188748299547922945861021620615926046625906412446432099168513155038991580605220401956791069384115366137556182139564488742358823341080097123940025300067517284778930924878910955751459704777907669404457869344036318798770970877713442107160140330968239262762665494528337226620593349363820029134544763662184464058793289179947472433381487113978917908202098792373619881928988661218709652794158085709355023356561210769378594508722963189426152253651375393219930765534111614204262494035681563596551667407707985080694354010734777041675350644849936598476171864121568475427360807525670263509551260988639304962738341117910550660155448948641518320808194350243486863195027203444353134233917352853728403517590122097735118730429690103289515168030167943561523520999905441873011714163263531575857730794352377188092162333021116942052310520758781621159554150615349722523397177084544669496144769845090834185019831505516617252985063093147189448865867120960471752532009673130471118548495594785396605452185951679742323876983920129381686007027714222377651075223583933948321791833576769262406958883720032702383405298993948954670658281326262436442248429578427589273646415262652472128290001294182798954463831153817140754067691954008352614044736692114457821189678393992467893367551438923367986873203609004695448386370762520666330125173035978874672371790143049959434468857246219980464231454449173108644812533866508493665018913300542437920621137486283886562534015240361637097561947809034685400303457480395194702721579549126811651572368225202710321893614205308570076733887339450480911020290811906210481358843301033727143396054898814934084870978307606214640573972717005740824466206658431975277317064567101441039308766223216320499701165283874005191972028953247302120225972480985597079180235450416463630126803857153916863588744071656043806837167690983378113655314065873516661435236458046252299087105567727180059110689813005619355875934900554390110477559550952126393753468489331989340499460262061876639345969523730423517315935321770200277653831419127209734619313749930452576386088921964076830715603840835161016652578110747218824500)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [37902568708151826247070095823893582158885967205193824780041236545133626412947419427974949143518258194253992908958592054203753519227441,35992595757030730907555117495721552150372915,1047492174481275717238509589382759215355571579056238923525055433508471325865163519771429772055352394389702458843716,8581055893112037538608622776034148560881974362293520743821212583967441109148332941907675811147522366770380947572499015,362234832399535420818180432880251019850,37731153502362659478074224747166894452394297427228642529986808822280364771522567427291930698393434891165527810648,562238000368539990728717330509893977654710427622455988233032994309795805684915925854956602265403696194375,6364974125737375899576852905089355829425411440682333538209657989520162463785800,309093609491354906444384049128791199354014084523897479525250733188261187726294667508789059690916873217914774636045133,126620033829854377212475698156597010894239657869376241391687111503784143583153743389543825113778215269951447886,37731153502362659478074224747166894452394297427228642529937670186461226391816389571855432563970710722693455520593,20742921002624445592308892716753367081845419089458542743651907454965372625594454081370172290448722158157839912910664029545298,2532094848953179393592394130463057505108083384943669768512194930755148675372722723186482850574842105127546862825851954003,20742921002624445592308892716753367081845419089458542743624940926079027308858677533256647881478897927032804971731791057625940,20742921002624445592308892716753367081845419052403265488536972854896524387342166140189675569843597320584772025608152505492309,20742921002624445592308892716753367081845419052398740703402837665538661738725988989165602827617755705635953839275213288743766,309093609491354906444384049128791199354014084523735719845247216288414365033868275699222334319903193123886815667921751,37731153502362659478074224747166894452394297427241806566396239834798466128939971531401891377723584282962362999640,2532094848953179393592394130463057505108083384943669876361854425736266913480280810679528328021365124250934278907687445337,1013490819000004036275397808400664530127473547308398382833769263796657199354673878067248871398212010416151690584922,1057713031819425397383707042624445948343258103734061095580446919525010246124042499106300317234873126339109797864283,2532094848953179393592394130463057505108083380418884728738459791917086301636285392371276284620156220410623547423332606812,20742921002624445592308892716753367081845419052396026826311336420096730226966409656488628823504960406441440342489646191715165,68034391364692440843213698544987065090228624110986106546237055507068596357341745883712005169783206961850998322878654554974,7991968493083681950412153695,20455296766265457861255987939255847834671718627176194913,20586997794061076181375535692436080159481171279435899746,4605853699018879330819607513081896295458288260161353340624540995458797134880286488940916213520523014644540259,680953650863436385512507313659446828456051889816423716022241935693128339241570436417561472519402568011327993085535078,671103149314337765709437553634410925004781954998807354355254862342066908798696133764707905955681339101126336087958376,671103600564824495268011383562324367048260338272618681763221520770288462944994044363030396127356641469569003600061290,1013791469146576942769711847690187890100368687419698474469717776842434752300654565363769153990302110572150763135853,20586999986313532177729912997970582788823388538382951278,129115360323777434333186086062296535674002301815796186678263313810523956245335306660160891565843727705700410223,35988368147227877705792133573959353435792241,309093609491354906444384049128791199354014084744847752055769498624640058871998457759255181484765692577800186803364722,8664786058560177887703117792340330240565115058602305801667812205721172861583637567137302021995548459464211719044309876,122913740066140281010608201901704814087831622494027926049847778050077643077501167243558102252513488259365577589,2415138503574247623345879819772309110863357976617846,37731153502362659478074224747166894452394297427213832988921779332081831663728855546575572525766014785015026656119,8664786058560159969745180369906645781026870511048080828503834328524893661670829856802332580707985412444265546187383672,8415797557062667192903728233923382900049209830512881770528964312608768835754708719416056767879653791097132336090817401,2532094848953179393592394130463057505108083384943669768502321702445880205454509661699864303318004572832452591363226182522,1013789010516060601413051400890188126263168153502030086072353130147198929519328074788988710780139593962251039646588,309093609491354906444384049128791199354014085076131563539086393337911474579164494475811798699784316177096187643536253,316485093418295527114170459143764973177024175355188339812512182998162820075047601941977796746051508723043708356895614,20742921002624445592308892716753367081845419089458542743651899226438102556481033487398968912083140365355659741323675482301311,37731153502362659478074224747166894452394297427241806566445378470982979934315751960882713793497574284986299818880,309093609491354906444384049128791199354014084523964879391918756907319778389342618986787758981654852048073263287477122,8664786058560177891531540855143062353085483315212335496400329254699096172700875439174779443130344614614511120453575555,6182240287238176822066897458823307628948619641525845983709126931354467388466052,69610099754461496045737683790867764194453273007770300768611587825237576925250747520542553353055904271521758954631481893765,35992595757030740835254539187427234854052742,557336846411164883012778924258318661183821087880831899781191424821060966018692400769634937342673491326628755553281506464080775,45615444405499902315158577494722423616331194555151421774949166499619097003045348108195777101101500985440018080911501866148744,8580824239715575638649230271334894155513416869333495694627872924579646534573812708271074112611206365273885358233330569,373681720569855199464761888806907119249002507674485131059880358227926786347701953782530482422953214293353442235925303524746961802,8497327532225483433092994449481035422355281619148602680165054081556849344141966711703821949124724520970837377228579731,8497326630201633840703891829150511745439228984363684741622833939685324267364919537450378622801245406164286484118610836,2967419107278430314271948121839390065533845,10750244246116578343970461430548399188575757208,3000331890529659092627436997640676282249703034734351033420558419876897311975480973427441088884684065310564301662293890366009625387930,4671455130719544946519508368453411213417761692368303264216924869060357859707627373619598032943748581088993091087372691714561123229,69610107143991307099171675625205366738238623115778927395320209471332779802781955699505438213015260466427991922407117005727,570248408495923907956234976307696719852119371887999528186326835207405991556781440725986020474094952586782825313076465740391345,8497326630348435671726366133754433309072895745326167188922878850062025729034977567304288324070609076296679626366886834,227086119261622140737724136934806544202045388447023162659003914661401295168435,1037271317131921298276055974624172146396807188855883887442030539477702485103406925369603085147444068302512648725436,232516524942014562894080454994983853797924466870815653097057535907958507021246,109478932124239123687034596447478268451062132796759971270665152,24264604741408547612135159996686886344465261509,65442646013431767814490816619463,1057684739227217778088073224169553828640461770142719652155791590470762222878109739289319123738798161451596101297096,20743132854902244140549900153355857521825902710144982974474747732463400566230859035649579133665983148615480904025239797736395,309093609491354906444384049128791199354014084523964881038226881372274106044521365995254634409080837517423240676484044,528804409456555926625603736955888589,32453588691065453448841339924095951,70296009876373811516281837781271745010745133975908853203711591055774542487996202436072025224855938624361461103075499549648,316485093418340325290290624417156452356768587691235779184962008113648078404398173097313951759354368733878198869271506,66314155801088675528019800073171,575864912907254263941380815104178135128024137530645325555368119894060885529994325756343901482831893069972585050199999064941524,10165348104068365455002471148349099481486465374881474723360090490823006055310275988828274623990362218629800918,2967419107278430314271948193896984103461847,8497327532225483433093661994318624138783696133874477187025943291955327246115045177473637177294182165462800501282284505,69610107143991160283897810129626627517490691644362579102953686870286474159258369657508539236704507794042954224865003021307,1037390854333546589721920389902267335591541555862372409500797130776469555901957508169051838054807464971523888096254,2532094848953179393592394130463057505108083384943669876340462062752340910778672240186638080657221671736429997733879849983]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 23956542189515106808664079056010749258447275948294420297279300277449071717506436734079974741603266469738715398746250425637866934006150016950743842243313109915821138239579394898332146030867185343464259952908577789835906010884282881932984053259998748434589254011039894410046663976251196705222584354304123811241268917380821314228726068526032597034907767304017642818065293269261198960342303710416001314646406414939375180241165481833701042977578443383645809556845474724360251356863485832612874895595694621912140745985002416928687128072617049602858300446857564243137860337516963596250289685705185913589688826220940196538129891736281463220009757899485930873712462179305502220693588066675686400465022912193523585637069181279598183630640568167183629785938875338203007836984013036528474839682668198945496284106667879937124338526131118961404178383768146799796848166142497794005086655950937794308828618438029588011295060255343576830656881046897686927639813267370769416582315040855533022305978291312482422895377386257921901404622856630776295125458384735947335232553134423513495853166552312977820503466947737943909543326246626445067464179822415523853461651234593430017405821439924484978013041921857501202076554211913532533528323260346518980654055253393193705242456548491880765607639596312494181958777500990837862233821292490024129744883172474616165743148753650790256767860900961253795286834414510306762851580388203265777625132964026485526213514038381423804268798792631598078563686531632845649225647122940454255653241919043515225111862285068420734637595158692495766332248140515781531889528604975277047408065115422181777596124203449081019554194602301246418038651910748811595449900481451576608644415267047184495199215654337177631674558504395608229101818329407771312741728272647427887874698288258716608655830417786179926292444830007919560209550240957971915495505848096405335600129425202979551987036086783458963735620290094522596332135263303220166280484427397345545721631899415973333551412280920959394420633027917623139436596968945530580586278771466707860901637502497046289588813241832833633738996923859981888496866474835676813569677965002348518865273423099001732597573999805925057092062986330127188274748113137319740635146424267641548179726879490486751994096319149136487674012429284299811187714272170446814239475262949221994894772294450100297448611103976912727464291461256374037464997210417509689129967371608244127754184263820863800738998356954921124610442751114102646252709004675324200978549248189557233896136304451741860407864076959397603194058444052072464685595482544011642786547676362707814227498469795468993265655520900702640560947246306274289461391835240825363403885069320687573634232642700529153115486505300896049765240148289038969286549973411338139767024264937255602272572115375642544690289635844370209020905366959526185020358264176004392432637744991120302783820718721765409489377957594829967768239177103731923851814361349790943891564435392401108854108138600032735397780217427284808151331016984375884897620019987474747524954643793783008379040417026016220104138533305610910082442340309769971748821161505462195552026119255470123035251113932530013357900068854341679292378096)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1037271427273620496985618853176106180600238271970022674062744979471405321713607747055320159061397412053617286947955,127867697076678835430869799495252200378208970461688641746950065481897470200743170924570801472951819332214695034,1628370059471126018613804184132073417548329652391519434,126620033835595910365031104458074829240423413953428311147781794149401791424979870012442186912239937359636964699,1037271317163283739772993858459203788764055628136311872523180358728246805324529308157141998097406330348735891088831,1037271317131921297641910377907878830755148915569304347122467539936460593441481987204982410396136037713782371362243,8582055433275667097246786612187309272818277116911622371376273002177152609506207675147026239768488906103483875901679053,313496019320831219192404893628216326297314254044353541751765718093398923738177932292056632026952771153784389947485120699130907383734314495]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 726624304059159794319175454046924888468288744503954477958942510984506203913514001350473743807025992365480833522529334500056077856295864668781199346585908797863796187363568942449514941215659536541057011127659147860027431792615934521312984922220179909559103093154515330049723937558026190381909274849760997971418771333961832293988548092106090969870212158305838472556194934412055555301532942339537419339739829353816358897465355004560455809949212191477481736204276757494741617982248159372600960963317001515358472985063509696598430866290719411691362590656070910704233460883734164804809361449677203191060430962129179400475629841410917157644116450165109196349652716957132094278433988861295756121584671759916065311602219993576141434177426119080016918396652314946143536763216405049637361282017072711316080498420441507718597327525389495529736869542052888593787362635229554103210709828550959595797969788783437266795059332338379421190231406326682712682971090607987056030112536282970436612346822559946502427728105627210917518329924262271918858683984897862630076876214403266996552449604578673593033077991421775749179221273997050277422845716652200936977697828773346983653170307744206239516422043390558751163087619465110257487670941316773108415637759925749804764057891202309976049916899595423794569408271306542033035774703626363309009091647519937493389105562012889336479078641199656227863904979754818515153100875090744802425153848080820117346994319724885751546512401530094668700897585478320396700463667530603981965083070940504834318983464381958173790521410758652972538842939158766000743851483706700945320663221539147678157791149593609740776960874387756025711895211330921534047484327226182176157100103063094899088348421836089190238982329880414562140702694139852578668468365456428904120819319314894190180737537511046179477511750880719736568578942405881414956009051234163103842326142793734406968316022083472367755137447965103675626762645863756685387481994607536827760590745468975965820226446179796817699284124193755638779114458368602815162706408680186348266311064376500012094067116272045262135533883837079226472919183171388300981291027905617220477720155724292603510414948748021663528138289731203676201351118981963854905500870499729462221798502171706997492200579035277106161213335904714489464661066186221037271360870675880975032700811474631159837733585503829472539620847992463028083169349324335390483097181687199526257202129375356011232953306582195410092773410929435922287096133583898740419026022594998162675249909837483629380801038255826492912188810444578472060179311316424482380570293789026228643301796971333754567990515557754115836313729786566977512685161691648807343691635360708434298829057160942360012679174157235786430831836796571648696612159831742896347745214677822054018685937060203664729987359791509569412835903589528215330568865223067419803884)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [562238000368515543312940370249254918879185578632536332012508397746009069632840958055966192250613580015493]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 390 s11 9728 (Replay.Compact.unpack 390 9728 491721766678440898041386837191643409460319532165473732746401428472995554737785190860774011684310119057323272238322504806298256986855996393672125116946097615318416100936050401119918358528131089688912129952425146216564397767761664150496127703847418797969106662648273177009244897531105749524737570790953130642806104551125436510426574010652387497726052841584108062640965502709473934475329535408915863994389491620646313814472088441999739398099386145696802793945329578270009804418902408790686016631941808557724165323459917879828557863948904910080410769498757894102574631470528836261490473874287572559009402987850577574069632807012660580915819239586344256564419529222176723020362466432769664554962308803580486756355246427769223836084043734847417370536621887735123799518320420945834258454038244993858851283906294975999062986730149975864603644980528054432441918578050351922287061866115510513472708146893633955620519938413721887387893412498686152033664325502227615436466934307524393433617050574362177553378213775787905420235598796779177796470379379142186045528842889121975125936821529491983416873762443385245718830865626363239736784103926843287962963091964336104813957018938271328422910748105010741719154022477439976505188136448559254641631173584492462900846658171132040378587936048402336294892424658074729540386681800764392115737317655157389188378464020196219296493462467132042976162077802237797123688768045434484723977139047152842277615004243137225931619443596158268984095264262370938803948672195661407592638418770693972379552228852980682143232247842926143408668462665020717936499394273606882944150956458698514905046990074649181703365677722135940156633934506828458056369984443953911752472272750476132044169119016186835300443890800949594254532910270189674880723521222573781251525838023172853474174640847598215692163756777612274761999657270413932497186577037702698445773287099826811709595254449589477193582272924045433022369830170821391132357921824607447432143040681932516252787369685805739869876660236891522932129728241484004894456522993836353276934498810518775152164676696888918265342025249492566754968246106667124606388730268348665156013308268961213227236803463228371086657973870009457889124966125910229166063645324030600223212557324445835154973502568126874004)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345755866212252781151988383418109665344712357487928229892638900840 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))) 10117
  rw [show get s12 10117 = 3618503004345755866212252781151988383418109665344712357487928229892638900840 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345755866212252781151988383418109665344712357487928229892638900840)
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
    (b87 : f 87 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345755866212252781151988383418109665344712357487928229892638900840 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345755866212252781151988383418109665344712357487928229892638900840 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=53 ∨ z.val=60 ∨ z.val=64 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=152 ∨ z.val=155 ∨ z.val=158 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=205 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b20,b22,b26,b30,b32,b33,b49,b51,b61,b65,b67,b76,b77,b79,b86,b87,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
