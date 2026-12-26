import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4522433) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 121506572230805)) (.fork (leaf 466329117457) (leaf 66526426882121))) (.fork (.fork (leaf 4407807) (leaf 1163737994057486516208356474966)) (.fork (leaf 70926889590849) (leaf 16084282273381965851))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 442166977231)) (.fork (leaf 56628540203047) (leaf 57842559)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 123709890961621)) (.fork (leaf 70927023824959) (leaf 4506053))) (.fork (.fork (leaf 52615184480) (leaf 118209782161559)) (.fork (leaf 55597677) (leaf 42548682827))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587997) (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761))) (.fork (.fork (leaf 136903762043033) (leaf 16404059292234702979)) (.fork (leaf 139104396091565) (leaf 86322065858587)))) (.fork (.fork (.fork (leaf 462973264647) (leaf 140200551768223)) (.fork (leaf 54516201) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 121510599237829))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 4473269))) (.fork (.fork (leaf 41206341687) (leaf 139103053717661)) (.fork (leaf 434381398715) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 141303956250857)) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (.fork (leaf 689) (leaf 123709890961569)) (.fork (leaf 113811198713999) (leaf 124806583574659))))) :=
  ⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475457037097) (.fork (leaf 4588029) (leaf 54225993848))) (.fork (.fork (leaf 135804115935383) (leaf 55794309)) (.fork (leaf 4407735) (leaf 43219853397)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773)) (.fork (leaf 66528440279127) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))))) :=
  ⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 139105066770555))) (.fork (.fork (leaf 4407763) (leaf 124807926014083)) (.fork (leaf 130307766132963) (leaf 85222285795459))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 99516876496949) (leaf 601))) (.fork (.fork (leaf 123709890928797) (leaf 467537224469)) (.fork (leaf 4555263) (leaf 1163737994057491022557568614486)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 460020114175)) (.fork (leaf 673) (leaf 4571533))) (.fork (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)) (.fork (leaf 140204444672183) (leaf 89618989211651))))) :=
  ⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 4424189) (leaf 4538837))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 42817151055) (leaf 123710025097375)))) (.fork (.fork (.fork (leaf 53598585) (leaf 4506097)) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (.fork (leaf 132503030833321) (leaf 99509627953203)) (.fork (leaf 136903762026649) (leaf 107213323526147))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 4424173) (leaf 102815008776219))) (.fork (.fork (leaf 141304358510783) (leaf 4563499)) (.fork (leaf 54696447) (leaf 4489723)))) (.fork (.fork (.fork (leaf 51809779796) (leaf 56630687899719)) (.fork (leaf 55450203) (leaf 42145980485))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 435992208065)) (.fork (leaf 132507057856721) (leaf 57285435))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 4456857))) (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 54352341)))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 131404458746027) (leaf 140204578889951))) (.fork (.fork (leaf 70927023808577) (leaf 15976165094388424707)) (.fork (leaf 106115288719541) (leaf 43756789853))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407775) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 123708011454609)) (.fork (leaf 4571523) (leaf 4538779)))) (.fork (.fork (.fork (leaf 48453926946) (leaf 55530505183301)) (.fork (leaf 129207851573347) (leaf 4424185))) (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571585) (.fork (leaf 49796268086) (leaf 4506083))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 40132468775)))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1020129090227928585098253926428)) (.fork (leaf 1163737993836125587323841855574) (leaf 15940131898786537499))) (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 44535523156041) (leaf 4424109))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4587973) (leaf 55614063))) (.fork (.fork (leaf 140202833862871) (leaf 53565813)) (.fork (leaf 4424177) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 57465681) (leaf 132503030849709)) (.fork (leaf 67626206978075) (leaf 123709622493337))) (.fork (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (leaf 120407060602907))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 4489697) (leaf 54663675))) (.fork (.fork (leaf 123709085573265) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 1119166711812874212685653246020)))) (.fork (.fork (.fork (leaf 51407077454) (leaf 47834058006599)) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (.fork (leaf 623) (leaf 767577834835412069279418597398)) (.fork (leaf 53205321) (leaf 105014032031895))))) :=
  ⟨⟨⟨(monoC true 21 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224751841) (.fork (leaf 62125695672361) (leaf 4473321))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413)) (.fork (leaf 106115691372719) (leaf 42686259806)))) (.fork (.fork (.fork (leaf 444985893593) (leaf 44535388905489)) (.fork (leaf 1242966761957119472988094644342) (leaf 100617059377319))) (.fork (.fork (leaf 58203051) (leaf 1124119076801860423673539772486)) (.fork (leaf 4473239) (leaf 457201197817))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 1183538385630951721292142985310) (leaf 55528894341157))) (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 4473267)))) (.fork (.fork (.fork (leaf 575) (leaf 1134023806189555049689116655690)) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119323) (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 4522451) (leaf 50601672770)))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 139103322218653))) (.fork (.fork (leaf 53008689) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (leaf 131403384741935))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358969569) (.fork (leaf 35737416622125) (leaf 4407767))) (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 1208302022488926717672722595944) (leaf 56187573)))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 443643552467))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 4489725))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 128106594902153))) (.fork (.fork (leaf 69827109511271) (leaf 4588017)) (.fork (leaf 88521223381137) (leaf 57613155)))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 132503030833297)) (.fork (leaf 136904298930329) (leaf 4432411))) (.fork (.fork (leaf 16228415060087103611) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219))))) :=
  ⟨⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901619) (.fork (leaf 130303739076653) (leaf 96210556149775))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 70927023825015)) (.fork (leaf 52212482138) (leaf 118208171548823)))) (.fork (.fork (.fork (leaf 95117218521101) (leaf 135801968418967)) (.fork (leaf 631) (leaf 4489693))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407711) (.fork (leaf 4506031) (leaf 141303956250817))) (.fork (.fork (leaf 123709622509721) (leaf 18143888236565)) (.fork (leaf 128107132035209) (leaf 69826572574823)))) (.fork (.fork (.fork (leaf 16516663028424859803) (leaf 4538777)) (.fork (leaf 105015642808479) (leaf 124801482776611))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 931005867408065628105368862776)) (.fork (leaf 4473335) (leaf 58399683))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 96218744217647) (leaf 140204578824383))) (.fork (.fork (leaf 122609976533143) (leaf 85214097530891)) (.fork (leaf 132506789388457) (leaf 119307280507029)))) (.fork (.fork (.fork (leaf 458543538941) (leaf 136901614297269)) (.fork (leaf 655) (leaf 53959077))) (.fork (.fork (leaf 4424181) (leaf 473577759523)) (.fork (leaf 583) (leaf 101716972740661))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522457) (.fork (leaf 88521223397517) (leaf 56908557))) (.fork (.fork (leaf 4424129) (leaf 48856629288)) (.fork (leaf 133605897822307) (leaf 55073325)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4506001))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 138003407855771) (leaf 121506572230797))) (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 1163737994057491022556762914902) (leaf 4506055)))) (.fork (.fork (.fork (leaf 16079778123998781467) (leaf 458812007165)) (.fork (leaf 101716973658265) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 4440461)) (.fork (leaf 141302345244833) (leaf 473846227747))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 139105067245805) (leaf 66527500755017))) (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 4538783))) (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 86322065793051) (.fork (leaf 56531679) (leaf 4424161))) (.fork (.fork (leaf 54532587) (leaf 1044890913106887354177939357734)) (.fork (leaf 72019286728707) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 134705007239381) (leaf 940910596906454227163330347068)) (.fork (leaf 55401045) (leaf 615))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 35736342732817)) (.fork (leaf 822053845287203943693542785036) (leaf 132507192074449))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358772929) (.fork (leaf 35737416605737) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240)) (.fork (leaf 139100905971885) (leaf 124801482793059)))) (.fork (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 9 (by decide)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 645) (.fork (leaf 1183547452611514839355532492894) (leaf 53778831))) (.fork (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590)) (.fork (leaf 138005018599603) (leaf 57645927)))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 129208120270947))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114909770817677) (.fork (leaf 54876693) (leaf 132505178546321))) (.fork (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928)) (.fork (leaf 128104447402121) (leaf 58384717)))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 134705812644067) (leaf 98416693764227))) (.fork (.fork (leaf 55253571) (leaf 52822711)) (.fork (leaf 57088803) (leaf 105015105675311))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 6 (by decide)),(incC true 1 2 1 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 4588031) (leaf 123710025179351))) (.fork (.fork (leaf 16408510665058967587) (leaf 1208304440598833875861399470184)) (.fork (leaf 56171187) (leaf 45501833335)))) (.fork (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 4530727) (leaf 123705863954577))) (.fork (.fork (leaf 106114751766673) (leaf 955748349207967563039883952259)) (.fork (leaf 16480616639220310139) (leaf 4440557)))) (.fork (.fork (.fork (leaf 120407194820635) (leaf 46843117578)) (.fork (leaf 4588001) (leaf 4407719))) (.fork (.fork (leaf 130304007577645) (leaf 4522491)) (.fork (leaf 96210556149799) (leaf 51944013910))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 4424157) (leaf 67627683438675))) (.fork (.fork (leaf 141303419347153) (leaf 141304224555201)) (.fork (leaf 16228362279233740827) (leaf 66527500640329)))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 461765157637) (leaf 140200686117039))) (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 985462536780692576485103419406) (leaf 445254361817))))) :=
  ⟨⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 140204578889919)) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 55958169) (leaf 101717107974313)) (.fork (leaf 653) (leaf 111610833232003))) (.fork (.fork (leaf 53942691) (leaf 134705544077493)) (.fork (leaf 99513654485013) (leaf 4596271))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384743) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 1153833264669796396540917596242) (leaf 4596271))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571537) (.fork (leaf 452368769771) (leaf 103915996749877))) (.fork (.fork (leaf 599) (leaf 96218475782191)) (.fork (leaf 4489727) (leaf 15935627749403353115)))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 4505997))) (.fork (.fork (leaf 54122937) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 139105067180253))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),⟨(incC true 14 28 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 3 (by decide)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473301) (.fork (leaf 455590388467) (leaf 5218380))) (.fork (.fork (leaf 123710025162911) (leaf 53582199)) (.fork (leaf 4456945) (leaf 106113677910169)))) (.fork (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 89620063739907) (leaf 16476099295160590435))) (.fork (.fork (leaf 87421577486363) (leaf 463241732871)) (.fork (leaf 125909315919971) (leaf 4522465))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 132505178595473) (leaf 4407803))) (.fork (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)) (.fork (leaf 56630151028807) (leaf 4506085)))) (.fork (.fork (.fork (leaf 55433817) (leaf 41877512257)) (.fork (leaf 435857973953) (leaf 122606218076311))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 35737416605713))))) :=
  ⟨⟨⟨(monoC true 11 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4506089) (leaf 56351433))) (.fork (.fork (leaf 113811198828687) (leaf 54335955)) (.fork (leaf 4506063) (leaf 476799378221)))) (.fork (.fork (.fork (leaf 96218744414255) (leaf 141304358985919)) (.fork (leaf 70927023808625) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 1183547452611514839356069757022) (leaf 85221614641283))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440690401997) (.fork (leaf 136905641074869) (leaf 123705863905425))) (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (leaf 4538755) (leaf 132507191861423)) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 48185458718) (leaf 127008828055651)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))))) :=
  ⟨⟨⟨(incC true 6 13 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 140204578398331) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 4424117)) (.fork (leaf 467805692693) (leaf 141304358969537)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 4456919)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (.fork (leaf 57730333745161) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890961617) (.fork (leaf 96217938927759) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 53746059)) (.fork (leaf 69827109511255) (leaf 138005152948451))) (.fork (.fork (leaf 106113677893785) (leaf 40133315338245)) (.fork (leaf 99513654485043) (leaf 136903761928345))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (.fork (leaf 4588013) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 137997098901611)) (.fork (leaf 58384695) (leaf 103915459813421))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 4440517) (leaf 66528037642343))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105015642742935) (.fork (leaf 42414448713) (leaf 4522461))) (.fork (.fork (leaf 53401953) (leaf 66528306044981)) (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)))) (.fork (.fork (.fork (leaf 18143888236557) (leaf 16512158879041675419)) (.fork (leaf 4571545) (leaf 56498907))) (.fork (.fork (leaf 140200551833775) (leaf 124802288148579)) (.fork (leaf 133) (leaf 70922862583841))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 4522487) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 131403384971311)))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 70926889590897)) (.fork (leaf 4407751) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 442032743119)) (.fork (leaf 57826173) (leaf 134702322065461))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121506840682651) (.fork (leaf 466194883345) (leaf 4456897))) (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759)))) (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4571551)) (.fork (leaf 470624609051) (leaf 97318524526737))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 89619526868995) (.fork (leaf 1129071441200555326253214793800) (leaf 139104127590573))) (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 4456929) (leaf 4505999)))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 4260217)) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 51272843340)) (.fork (leaf 4440549) (leaf 55417431))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41743278143) (.fork (leaf 767577834835439091427274178582) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 53188935) (leaf 87421577519247)) (.fork (leaf 57252663) (leaf 141304224751857)))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 120406925860891)) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))))) :=
  ⟨⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 141304358985967) (leaf 96210421866511)) (.fork (leaf 54628696190) (leaf 55810695)))) (.fork (.fork (.fork (leaf 4473271) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 139104933028021))) (.fork (.fork (leaf 123708011454621) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 51132995575837))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987))) (.fork (.fork (leaf 4407707) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 58384719) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 50467438656)) (.fork (leaf 128108474425541) (leaf 116008879808643))))) :=
  ⟨⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 4538781))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 26941189365801)))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 16404006515675783203)) (.fork (leaf 1208304440340565946931072008296) (leaf 119307817394313))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 679) (leaf 54155709))))) :=
  ⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 4571565) (leaf 4465183))) (.fork (.fork (leaf 122610110881991) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (leaf 42951385169) (leaf 66524816023605)) (.fork (leaf 4555249) (leaf 123708011454623))) (.fork (.fork (leaf 132504104607917) (leaf 123709622395033)) (.fork (leaf 4407683) (leaf 16476112489837125755))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 137997233135739)) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 92919001391241))) (.fork (.fork (leaf 53385567) (leaf 1025081454921766890906921844766)) (.fork (leaf 141303956250849) (leaf 16223858129850556443))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 140200686117023))) (.fork (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952)) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (.fork (leaf 478275953455) (leaf 140204578824415)) (.fork (leaf 85214097530899) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 101717107974297)) (.fork (leaf 43891023967) (leaf 95118293082253))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 441898509007) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 4473305)) (.fork (leaf 4506059) (leaf 140203773255855)))) (.fork (.fork (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264)) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 4473337) (leaf 1049828770395719859609753681960))))) :=
  ⟨⟨⟨(incC true 7 14 3 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 50064736314)) (.fork (leaf 85222151577731) (leaf 55237185)))) (.fork (.fork (.fork (leaf 40266702889) (leaf 139103322218709)) (.fork (leaf 4440477) (leaf 57072417))) (.fork (.fork (leaf 131403384938543) (leaf 4522495)) (.fork (leaf 136904835670185) (leaf 56154801))))) :=
  ⟨⟨⟨(endC h 55 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 45099130993) (leaf 443375084243)) (.fork (leaf 140204444672215) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 55630449) (leaf 5218508)) (.fork (leaf 66524279136309) (leaf 140202833862863))) (.fork (.fork (leaf 4489713) (leaf 123705863954585)) (.fork (leaf 97318390276241) (leaf 67626072694811))))) :=
  ⟨⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 107212249784323) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 87421577420827) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 4538849)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 4440571)) (.fork (leaf 121510330671253) (leaf 454113813233))) (.fork (.fork (leaf 625) (leaf 767577834835439091427274276902)) (.fork (leaf 1178586625400023222798062420060) (leaf 67627817787491))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303419347177) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (.fork (leaf 4555241) (leaf 461630923525)) (.fork (leaf 445120127705) (leaf 1242968575382764907675556167798)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 457335431929))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 139104664461493) (leaf 123708011454617))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571571) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 4407755) (leaf 4522395)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 138005018534011) (leaf 97318389293101))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 117110136348821) (leaf 4440501))) (.fork (.fork (leaf 141304358904033) (leaf 62125695688749)) (.fork (leaf 4473303) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 1208304440598833875863278780520)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 46173003905) (leaf 443777786579)) (.fork (leaf 124806046703747) (leaf 58039191))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441272983) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 69827109511223)) (.fork (leaf 138005287166179) (leaf 123705863938201)))) (.fork (.fork (.fork (leaf 57629541) (leaf 4465183)) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 27 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 130304812884013))) (.fork (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 633) (leaf 4538845)) (.fork (leaf 110512261243017) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4571567))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 99517815234611) (leaf 119311441666201))) (.fork (.fork (leaf 51129505521691) (leaf 62129856897071)) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 56515293)) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 123709085573321) (leaf 931005867666333557036501762104)) (.fork (leaf 7129) (leaf 1262776220732490710621275799678))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 85218258296859) (leaf 458677773053)) (.fork (leaf 106115288703129) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 53975463) (leaf 4473333)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4522433) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 121506572230805)) (.fork (leaf 466329117457) (leaf 66526426882121))) (.fork (.fork (leaf 4407807) (leaf 1163737994057486516208356474966)) (.fork (leaf 70926889590849) (leaf 16084282273381965851))))) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 442166977231)) (.fork (leaf 56628540203047) (leaf 57842559)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 123709890961621)) (.fork (leaf 70927023824959) (leaf 4506053))) (.fork (.fork (leaf 52615184480) (leaf 118209782161559)) (.fork (leaf 55597677) (leaf 42548682827)))))) (.fork (.fork (.fork (.fork (leaf 4587997) (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761))) (.fork (.fork (leaf 136903762043033) (leaf 16404059292234702979)) (.fork (leaf 139104396091565) (leaf 86322065858587)))) (.fork (.fork (.fork (leaf 462973264647) (leaf 140200551768223)) (.fork (leaf 54516201) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 121510599237829))))) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 4473269))) (.fork (.fork (leaf 41206341687) (leaf 139103053717661)) (.fork (leaf 434381398715) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 141303956250857)) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (.fork (leaf 689) (leaf 123709890961569)) (.fork (leaf 113811198713999) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 475457037097) (.fork (leaf 4588029) (leaf 54225993848))) (.fork (.fork (leaf 135804115935383) (leaf 55794309)) (.fork (leaf 4407735) (leaf 43219853397)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773)) (.fork (leaf 66528440279127) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))))) (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 139105066770555))) (.fork (.fork (leaf 4407763) (leaf 124807926014083)) (.fork (leaf 130307766132963) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 99516876496949) (leaf 601))) (.fork (.fork (leaf 123709890928797) (leaf 467537224469)) (.fork (leaf 4555263) (leaf 1163737994057491022557568614486)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 460020114175)) (.fork (leaf 673) (leaf 4571533))) (.fork (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)) (.fork (leaf 140204444672183) (leaf 89618989211651))))) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 4424189) (leaf 4538837))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 42817151055) (leaf 123710025097375)))) (.fork (.fork (.fork (leaf 53598585) (leaf 4506097)) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (.fork (leaf 132503030833321) (leaf 99509627953203)) (.fork (leaf 136903762026649) (leaf 107213323526147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 4424173) (leaf 102815008776219))) (.fork (.fork (leaf 141304358510783) (leaf 4563499)) (.fork (leaf 54696447) (leaf 4489723)))) (.fork (.fork (.fork (leaf 51809779796) (leaf 56630687899719)) (.fork (leaf 55450203) (leaf 42145980485))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 435992208065)) (.fork (leaf 132507057856721) (leaf 57285435))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 4456857))) (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 54352341)))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 131404458746027) (leaf 140204578889951))) (.fork (.fork (leaf 70927023808577) (leaf 15976165094388424707)) (.fork (leaf 106115288719541) (leaf 43756789853)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 123708011454609)) (.fork (leaf 4571523) (leaf 4538779)))) (.fork (.fork (.fork (leaf 48453926946) (leaf 55530505183301)) (.fork (leaf 129207851573347) (leaf 4424185))) (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))))) (.fork (.fork (.fork (leaf 4571585) (.fork (leaf 49796268086) (leaf 4506083))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 40132468775)))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1020129090227928585098253926428)) (.fork (leaf 1163737993836125587323841855574) (leaf 15940131898786537499))) (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 44535523156041) (leaf 4424109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4587973) (leaf 55614063))) (.fork (.fork (leaf 140202833862871) (leaf 53565813)) (.fork (leaf 4424177) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 57465681) (leaf 132503030849709)) (.fork (leaf 67626206978075) (leaf 123709622493337))) (.fork (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (leaf 120407060602907))))) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 4489697) (leaf 54663675))) (.fork (.fork (leaf 123709085573265) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 1119166711812874212685653246020)))) (.fork (.fork (.fork (leaf 51407077454) (leaf 47834058006599)) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (.fork (leaf 623) (leaf 767577834835412069279418597398)) (.fork (leaf 53205321) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 141304224751841) (.fork (leaf 62125695672361) (leaf 4473321))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413)) (.fork (leaf 106115691372719) (leaf 42686259806)))) (.fork (.fork (.fork (leaf 444985893593) (leaf 44535388905489)) (.fork (leaf 1242966761957119472988094644342) (leaf 100617059377319))) (.fork (.fork (leaf 58203051) (leaf 1124119076801860423673539772486)) (.fork (leaf 4473239) (leaf 457201197817))))) (.fork (.fork (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 1183538385630951721292142985310) (leaf 55528894341157))) (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 4473267)))) (.fork (.fork (.fork (leaf 575) (leaf 1134023806189555049689116655690)) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119323) (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 4522451) (leaf 50601672770)))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 139103322218653))) (.fork (.fork (leaf 53008689) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (leaf 131403384741935))))) (.fork (.fork (.fork (leaf 141304358969569) (.fork (leaf 35737416622125) (leaf 4407767))) (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 1208302022488926717672722595944) (leaf 56187573)))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 443643552467))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 128106594902153))) (.fork (.fork (leaf 69827109511271) (leaf 4588017)) (.fork (leaf 88521223381137) (leaf 57613155)))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 132503030833297)) (.fork (leaf 136904298930329) (leaf 4432411))) (.fork (.fork (leaf 16228415060087103611) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219))))) (.fork (.fork (.fork (leaf 137997098901619) (.fork (leaf 130303739076653) (leaf 96210556149775))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 70927023825015)) (.fork (leaf 52212482138) (leaf 118208171548823)))) (.fork (.fork (.fork (leaf 95117218521101) (leaf 135801968418967)) (.fork (leaf 631) (leaf 4489693))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (.fork (leaf 4506031) (leaf 141303956250817))) (.fork (.fork (leaf 123709622509721) (leaf 18143888236565)) (.fork (leaf 128107132035209) (leaf 69826572574823)))) (.fork (.fork (.fork (leaf 16516663028424859803) (leaf 4538777)) (.fork (leaf 105015642808479) (leaf 124801482776611))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 931005867408065628105368862776)) (.fork (leaf 4473335) (leaf 58399683))))) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 96218744217647) (leaf 140204578824383))) (.fork (.fork (leaf 122609976533143) (leaf 85214097530891)) (.fork (leaf 132506789388457) (leaf 119307280507029)))) (.fork (.fork (.fork (leaf 458543538941) (leaf 136901614297269)) (.fork (leaf 655) (leaf 53959077))) (.fork (.fork (leaf 4424181) (leaf 473577759523)) (.fork (leaf 583) (leaf 101716972740661)))))) (.fork (.fork (.fork (.fork (leaf 4522457) (.fork (leaf 88521223397517) (leaf 56908557))) (.fork (.fork (leaf 4424129) (leaf 48856629288)) (.fork (leaf 133605897822307) (leaf 55073325)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4506001))))) (.fork (.fork (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 138003407855771) (leaf 121506572230797))) (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 1163737994057491022556762914902) (leaf 4506055)))) (.fork (.fork (.fork (leaf 16079778123998781467) (leaf 458812007165)) (.fork (leaf 101716973658265) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 4440461)) (.fork (leaf 141302345244833) (leaf 473846227747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 139105067245805) (leaf 66527500755017))) (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 4538783))) (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656))))) (.fork (.fork (.fork (leaf 86322065793051) (.fork (leaf 56531679) (leaf 4424161))) (.fork (.fork (leaf 54532587) (leaf 1044890913106887354177939357734)) (.fork (leaf 72019286728707) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 134705007239381) (leaf 940910596906454227163330347068)) (.fork (leaf 55401045) (leaf 615))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 35736342732817)) (.fork (leaf 822053845287203943693542785036) (leaf 132507192074449)))))) (.fork (.fork (.fork (.fork (leaf 141304358772929) (.fork (leaf 35737416605737) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240)) (.fork (leaf 139100905971885) (leaf 124801482793059)))) (.fork (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705))))) (.fork (.fork (.fork (leaf 645) (.fork (leaf 1183547452611514839355532492894) (leaf 53778831))) (.fork (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590)) (.fork (leaf 138005018599603) (leaf 57645927)))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 129208120270947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114909770817677) (.fork (leaf 54876693) (leaf 132505178546321))) (.fork (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928)) (.fork (leaf 128104447402121) (leaf 58384717)))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 134705812644067) (leaf 98416693764227))) (.fork (.fork (leaf 55253571) (leaf 52822711)) (.fork (leaf 57088803) (leaf 105015105675311))))) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 4588031) (leaf 123710025179351))) (.fork (.fork (leaf 16408510665058967587) (leaf 1208304440598833875861399470184)) (.fork (leaf 56171187) (leaf 45501833335)))) (.fork (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 1084509830362490931464203714614) (leaf 639)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 4530727) (leaf 123705863954577))) (.fork (.fork (leaf 106114751766673) (leaf 955748349207967563039883952259)) (.fork (leaf 16480616639220310139) (leaf 4440557)))) (.fork (.fork (.fork (leaf 120407194820635) (leaf 46843117578)) (.fork (leaf 4588001) (leaf 4407719))) (.fork (.fork (leaf 130304007577645) (leaf 4522491)) (.fork (leaf 96210556149799) (leaf 51944013910))))) (.fork (.fork (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 4424157) (leaf 67627683438675))) (.fork (.fork (leaf 141303419347153) (leaf 141304224555201)) (.fork (leaf 16228362279233740827) (leaf 66527500640329)))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 461765157637) (leaf 140200686117039))) (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 140204578889919)) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 55958169) (leaf 101717107974313)) (.fork (leaf 653) (leaf 111610833232003))) (.fork (.fork (leaf 53942691) (leaf 134705544077493)) (.fork (leaf 99513654485013) (leaf 4596271))))) (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384743) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 1153833264669796396540917596242) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 4571537) (.fork (leaf 452368769771) (leaf 103915996749877))) (.fork (.fork (leaf 599) (leaf 96218475782191)) (.fork (leaf 4489727) (leaf 15935627749403353115)))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 4505997))) (.fork (.fork (leaf 54122937) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 4473301) (.fork (leaf 455590388467) (leaf 5218380))) (.fork (.fork (leaf 123710025162911) (leaf 53582199)) (.fork (leaf 4456945) (leaf 106113677910169)))) (.fork (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 89620063739907) (leaf 16476099295160590435))) (.fork (.fork (leaf 87421577486363) (leaf 463241732871)) (.fork (leaf 125909315919971) (leaf 4522465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 132505178595473) (leaf 4407803))) (.fork (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)) (.fork (leaf 56630151028807) (leaf 4506085)))) (.fork (.fork (.fork (leaf 55433817) (leaf 41877512257)) (.fork (leaf 435857973953) (leaf 122606218076311))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4506089) (leaf 56351433))) (.fork (.fork (leaf 113811198828687) (leaf 54335955)) (.fork (leaf 4506063) (leaf 476799378221)))) (.fork (.fork (.fork (leaf 96218744414255) (leaf 141304358985919)) (.fork (leaf 70927023808625) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 1183547452611514839356069757022) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 440690401997) (.fork (leaf 136905641074869) (leaf 123705863905425))) (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (leaf 4538755) (leaf 132507191861423)) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 48185458718) (leaf 127008828055651)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 140204578398331) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 4424117)) (.fork (leaf 467805692693) (leaf 141304358969537)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 4456919)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (.fork (leaf 57730333745161) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961617) (.fork (leaf 96217938927759) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 53746059)) (.fork (leaf 69827109511255) (leaf 138005152948451))) (.fork (.fork (leaf 106113677893785) (leaf 40133315338245)) (.fork (leaf 99513654485043) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (.fork (leaf 4588013) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 137997098901611)) (.fork (leaf 58384695) (leaf 103915459813421))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 4440517) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 105015642742935) (.fork (leaf 42414448713) (leaf 4522461))) (.fork (.fork (leaf 53401953) (leaf 66528306044981)) (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)))) (.fork (.fork (.fork (leaf 18143888236557) (leaf 16512158879041675419)) (.fork (leaf 4571545) (leaf 56498907))) (.fork (.fork (leaf 140200551833775) (leaf 124802288148579)) (.fork (leaf 133) (leaf 70922862583841))))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 4522487) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 131403384971311)))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 70926889590897)) (.fork (leaf 4407751) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 442032743119)) (.fork (leaf 57826173) (leaf 134702322065461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506840682651) (.fork (leaf 466194883345) (leaf 4456897))) (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759)))) (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4571551)) (.fork (leaf 470624609051) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 89619526868995) (.fork (leaf 1129071441200555326253214793800) (leaf 139104127590573))) (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 4456929) (leaf 4505999)))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 4260217)) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 51272843340)) (.fork (leaf 4440549) (leaf 55417431)))))) (.fork (.fork (.fork (.fork (leaf 41743278143) (.fork (leaf 767577834835439091427274178582) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 53188935) (leaf 87421577519247)) (.fork (leaf 57252663) (leaf 141304224751857)))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 120406925860891)) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 141304358985967) (leaf 96210421866511)) (.fork (leaf 54628696190) (leaf 55810695)))) (.fork (.fork (.fork (leaf 4473271) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 139104933028021))) (.fork (.fork (leaf 123708011454621) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 51132995575837))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987))) (.fork (.fork (leaf 4407707) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 58384719) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 50467438656)) (.fork (leaf 128108474425541) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 4538781))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 26941189365801)))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 16404006515675783203)) (.fork (leaf 1208304440340565946931072008296) (leaf 119307817394313))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 679) (leaf 54155709)))))) (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 4571565) (leaf 4465183))) (.fork (.fork (leaf 122610110881991) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (leaf 42951385169) (leaf 66524816023605)) (.fork (leaf 4555249) (leaf 123708011454623))) (.fork (.fork (leaf 132504104607917) (leaf 123709622395033)) (.fork (leaf 4407683) (leaf 16476112489837125755))))) (.fork (.fork (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 137997233135739)) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 92919001391241))) (.fork (.fork (leaf 53385567) (leaf 1025081454921766890906921844766)) (.fork (leaf 141303956250849) (leaf 16223858129850556443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 140200686117023))) (.fork (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952)) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (.fork (leaf 478275953455) (leaf 140204578824415)) (.fork (leaf 85214097530899) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 101717107974297)) (.fork (leaf 43891023967) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 441898509007) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 4473305)) (.fork (leaf 4506059) (leaf 140203773255855)))) (.fork (.fork (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264)) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)))))) (.fork (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 50064736314)) (.fork (leaf 85222151577731) (leaf 55237185)))) (.fork (.fork (.fork (leaf 40266702889) (leaf 139103322218709)) (.fork (leaf 4440477) (leaf 57072417))) (.fork (.fork (leaf 131403384938543) (leaf 4522495)) (.fork (leaf 136904835670185) (leaf 56154801))))) (.fork (.fork (.fork (.fork (leaf 45099130993) (leaf 443375084243)) (.fork (leaf 140204444672215) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 55630449) (leaf 5218508)) (.fork (leaf 66524279136309) (leaf 140202833862863))) (.fork (.fork (leaf 4489713) (leaf 123705863954585)) (.fork (leaf 97318390276241) (leaf 67626072694811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 107212249784323) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 87421577420827) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 4538849)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 4440571)) (.fork (leaf 121510330671253) (leaf 454113813233))) (.fork (.fork (leaf 625) (leaf 767577834835439091427274276902)) (.fork (leaf 1178586625400023222798062420060) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 141303419347177) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (.fork (leaf 4555241) (leaf 461630923525)) (.fork (leaf 445120127705) (leaf 1242968575382764907675556167798)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 457335431929))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 139104664461493) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 4571571) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 4407755) (leaf 4522395)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 138005018534011) (leaf 97318389293101))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 117110136348821) (leaf 4440501))) (.fork (.fork (leaf 141304358904033) (leaf 62125695688749)) (.fork (leaf 4473303) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 1208304440598833875863278780520)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 46173003905) (leaf 443777786579)) (.fork (leaf 124806046703747) (leaf 58039191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441272983) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 69827109511223)) (.fork (leaf 138005287166179) (leaf 123705863938201)))) (.fork (.fork (.fork (leaf 57629541) (leaf 4465183)) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 130304812884013))) (.fork (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 633) (leaf 4538845)) (.fork (leaf 110512261243017) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4571567)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 99517815234611) (leaf 119311441666201))) (.fork (.fork (leaf 51129505521691) (leaf 62129856897071)) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 56515293)) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 123709085573321) (leaf 931005867666333557036501762104)) (.fork (leaf 7129) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (.fork (leaf 85218258296859) (leaf 458677773053)) (.fork (leaf 106115288703129) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 53975463) (leaf 4473333)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,8151543455005983469011308599,868114404225655702935146570,35850991769168171140677772636156119513927768,64095750325580225478420028559457,3961659608259595000986059673699,64313627772494452406802274422884,14383355602767982,35857697722703153875631856393451900177059970,127596536630518583433,116292382422731106390154,8451416384296620163979120781,8451416384296690532723298447,559878120757257931113495510918467759,35851022341412074193742849423718505961853111,147384471746,78929162243978103665840319288393709218534827495623,8212023098997335974059544784,8151540208379026496130224337,3822993396831870252159535780050,3922040688347417082706274947283,4476666847251496850742610890964,4476647504438383016675815592149,36775956694,38386766039,38923702488,40534511833,43219194074,44830003419,45366939868,49125495005,51273240798,51810177247,52884050144,53420986593,53957923042,54494859491,55568732388,56105668837,56642605286,57179541735,57716478184,58253414633,59327287530,59864223979,62548906220,64696652013,66307461358,66844397807,68992143600,170744811761,64987767121915256146639552876786,65205646986681122304280148152563,1901354979573,1907260625142,127989809984170758392,70363060031578063471875343061250,15624128417435907,15575371702440196,1038482444534174224814343,8451416384314775299976958243,303476245283290184458277160,64095780548725715844149396214057,1761687081268,534384122154074030099481116688617784,120541450554,122688147772,146312696125,150605435198,148996395327,145238757696,133428187458,147384996164,64095819234351943512282986811717,54766539079,36347989616469660874584916725633354,329669071140211767414142190870798504270,129132171600,133426352465,114098213202,35846829956313368569079710816250381755060566,118260847290719539544,121467608145554379102,117432083801528930667,293749319577384727368637303296700917159550882160,1344012992422486294958008871585589908982561201649193340,2003742097826675095729134933089820612137341,252573684006177816238196290913606439294,300707184746433506198922790247562716371671421326,8153984033592630577723019665,4482700129461215894136961126892461298067,106551312390378294972820,148461097365,146850484630,150606221719,1840079802776,302758984350675432958352233207348231210046427560,959924146214113622600290730,4390452646498761488060939718161053356459,4463560186266931861070649106476472308144,43812342201985809133755960339599793,15324652449206709,1797660381624,1803565961657,129130860986,15320253865824699,37808897559263344393583656522289599,1031704150026294503215554,69236481321630906087779769586117,145237709254,1798198038984,1798735696334,311057201673539447808240220712296157648,150605697489,148997968338,126769088193474859476,122729011869162672597,567164715057864448183450861143331287,1846523040216,1852427899354,121503641340619854299,1834710438364,15126698479161823,15478992077165026,1028742545615871454319077,1025495918658898573234662,1022249291701925692150247,15223485031092714,25151980588367353846827924534792683,14682453367886317,14682447462109680,145239020017,281811021314183953288591506789509632498,337644682622688423273093138116352283123,121467801659600867828,4481372830401590568666123720855793799679]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1460529870283346251824523002621495804257695521316170437217437471301289028540965206346597846305927281376014422266058776715631805127548875547325867023528727319634751864323045704907571949343874007302775160907980623261236344513374514128522802594699329965756026619004429079223972631691121171853437002376059058672250957527755605874207493621155290403801611496447327697102508956206874574736435900180229435231392484065662000659543131373847244548413189734791324445637214486045283818435230896495723846663237568650628945976871557736125709987155464731350753191422027408327881193561020392627174592355997679759108400961574800817624956539831117496498099072235179514564721086886005337558895512855080234458754669994081179463631789227985431666961476243877910769920319895808382327313582652196164235670408780300699155254322848754117424098841391061160279028457934680323778304916539038384421973798139816319336796904642065735681810416049939223791821957259838312030653411774028553169088213780508026702682157277345543607360639341897887344963031177327234442640719001964215510777853070606547159868781559410176103954471038217625985534422572217780423722843741064498871268456378248830792494585776290413971871296999464382639444543473482817242259471536536211907635295819661077030402972192607214289568445050492719367376210551117965878844798201203476962737004661753622575646313825188526674082817437722843278489900302203833094498708366474464979037993970237680987582480455736854106142097681470441856923492770040165829464134619693181491529405993624423115441733560717644173562131125242870310830053438938187459322400328372671125409761343496897725314618353398966064484519724355372376235805814998103202111000042007103150659907887084740085716572702922000129734657361294911372850542785991890402772736850870898093963622980870881723884710069491234205056247117116609387807942342479594516878392830661044089487698219596257721106074707270696018114164199815530876879814436318383654512597135626397426429120404722712261366464088110618687453608005128659244846507399656809274855914200914463077924159240928217662024952526971955552911891759756978809926202010665068035852841190714462419077318813401830392053569958890844884321822456008044484566281607338817918600177079855223545384550450603519944189232143461878229663271413405830947073255518299339077471785510101266995294921156948390869588018494693580561559777755299760932782077648303566729996775911989407794791357546616006569622128356992005736339516237462692247104100469470658489026549427257274207469975109513255521653485137433929731735931989003294855987533871467606622489489004851252511166992517667052268685276260020129597975490200127376873068004130403534556829665084812485456829750710344457995336218742134269501188673140705221726247875004970609904069214578943995494298486582581177567495253725325936832781132092491338100294269194869693004895667771741167819732721385394074103136074075448027322566303861956398642876688365588998697593660342291485467654173339177103157511561324095358313821575157746987867300330069405728042493940831865635661298448135489062204928346045187686531332212868979166493932314624842238072568282620627070727550823656492328626908090337046080750075489768849656742348204772240473428321274512206103032954159181781099493283558356769847183283073267048555855521049507963070489685176322496958771192345485088359583530)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [15421421283807747,123125328636371276297,15131114779873802,119089606531404501517,126764729727234609678,4721985020816235739213540194724495856152,32129357318943664109058115315831321,147386503706,70581075010332554258768285504030,567179788214572678761046820105851434,147386044971,4615343940339763719919879950892,148995609133,122688934446,15025548778312243,148458738247,147386438216,14928779943711307,122296565148254540364,135573836366,127161046494980149850,1051739115552189626389083,8398524109233535368553402972,8345329897430965788102201949,36097637999154036990390311459033499132072542,126372767029025149535,8371927150906203168004215392,36696546927986850750328706902376953707336289,27585295333006009325259093646643810,128386126751916298869,8451413137669663191098036856,1041729071504341245629054,121503834854666343040,126764681347112178308,123918058929422537350,4971874301383395579727426818695,124314230557874655880,8451413137669733559842214538,2003697564956783609333285298237214123528843,121936281575574475404,150607008397,127161042247548441230,3367337155829698736964179202703,68800059097207241285037682954897,303082807363423605350829432214898610843,297762730957926503398663511738413781663,69235813985132034476676201386657,1870148244133,285804709538530755002259443106017907366,15122317612913319,2341312181351504846707599446925935919960748,271180767299596173564473761249782141614,70581075010332608579074835452594,225985960004830868458990729612585734835,15623750214062774,271179793743935201531046476141237637822,145237971648,14981562944295617,35536663516926800410117125085893314,120674974606304744132,69235813991036703948119510979273,4757443905068046118244391669279564231787942548207861338834,4736615763168766612058005986942802563796,120540926678,4391827956366854029754321844797257650904,133427139289,11374692336923245319910532005471452449430049504,88065510182463744664310256677642258312948668699365,36347989611633514874268630997832423,135576195818,69235815202176403069772645077740,69235818830280045900932190638831,549169008486529847832570688017601274,147387618043,36348306535165232635871158169146111,200237143608161020100471015685572772423222267712262,14590089022247687,43893531317140859200334999466349321,297767761025218769955777777254577214220,15623756119839501,121900248380509000462,4179563652427549416711757435663,76006292801014731719675900597689718104484476097298,9278111914186368618124499584624895065051239189,334986226591506927531424716490396046103,46710264600,82949496030439603338681261477730124660962980270878,148457952033,14827588903342892,1045270882404120682926895,127596536656289436465,249914985150582943811691784691282252595,4377674729290289191532605588814795215676,300614932835631772097724015537989534282472854333,300704130371908023855274742997086408820205392703,1822360900416,1038482426519775446143811,36347989618887512621907166960292677,69927249525980883532012458185543,7962950731998134565216293707,1798197318476,122296560900822831949,1051739561584473791107934,14179337922351987,34400759437766595860423767918941066,1845984662412,1038482372476579113145229,1845986104206,2463369306442440060892648338367346337941002372879249,1857798706066,271180767448148981820602349381258843031,117432079554097222552,1031663868564554741027737,271180036934751020713509114522490377116,1031694024579704590013343,133425566624,1363491271099000420213171832024210770196053006320188891594855343,2308641085631612934034811810755975228691379,36843219267795362675362925625846748806222787,35977519652858941497703613126417145233773510,162028266282484363960575920260714533218156244927890784883667,532374232387833465962916436630410196,3070233959825051595828614075349,8451637450077511537241461721,14836409692427226,200236474558579816371931846038268112725506325451744,6099033274804232426413989097672454781447979804061947330967914402940911318307811,69927251863552292394157164565477,311059554541992192645243296406311113706,126335402425901577801360891646457709744817478742719575846984143738311105497775291328730111]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 53293220799087519388644173200605168605145142614130897220162549143260655747917880979299107336476169037668410364272589972697461671936726528997676726167199615141505763634359781992219652218438900176403805312469765844536016486279718609022504808395749984349829069722607795614310093658122118272894687295159664063018279134176151529575032011990508678436518684589888416935520508699661871395680158776022504971818529099073037105848970381170846299509316466500499230474122803564504160382346443120194461890886227066716288665230339089824611923873020785094076319424881582513318516359651225059617945188894992166549368164178080078146248348265507262190272172018174056217167490689646551650846736272407861893511781156651957075065454149721224597660570611254896005468026864992035035007625346259193810276312210887464139754009579251018176917730960317505999305720891173248811926994836000581371689724036612378066964363090873732278855338798761055940873585415942308265333937324253904977270386521976437250847126510411611493472848514175462984102986982058302082843025787624705127436233506655583148309155106389470727868980994754107446524283751840008702147054841104006488018381245548530509741490820999729480995520217157424928524372010142844490858158461433957849363168363466477007875334502115036654881579211388250462563135577469832855048828205666202293046785687630797869998552074895527072181355531518853200833645937237321564932803815017388484560727908248547841732020938908047269414137555236496664254332319304469687231298573688992495664902873234502069126141172308436004550480866614496028545972370146455436418860913815365264172669472327040340003730584256745786875814285285481459583097915046173036233173161201924415256309604250165744444051799095880496162212780940037632106483904095519318618943520905031435420479294086261216603525463542887994295641125224589747837352457842908496065159564069296814428550392349712166638091321779732175494183837564820557633040428608554887126555506809033973183371150255111734139660651071812075046218275416188626954260559119981649340583351143236084864671842573815665520616206111862207660712479860205338533527881963821863257119931143604468878543694602902652224521680535748204899544416694459594377507941065422348840903614261381638745595032906569307172775116227680665585257576408568674460178340246754883666801637806728272202757571421487657682065014677497666267123257638890782953942622617101686885539532337056425148218976503379229231913873247236334406970725853739269891078967607674113028494633670643021194652191138292281835428672804214731869025975641752187711985085571473156717817348584926571034158649440865137343784712529678383328932545821227521593604067699463279099939416432008862645012883640763666740794286676467273760613269967880948143283242613239706559909813116102761028336480698795690360996030008085166548195463198629702448486910803451560377258683823626396634468577028571349929561218395472969306957993479442859038832649231542802803618574387124290126270025950118564661513879091098114954174192145286459566208210591116149096034458373395964850039730708722455377941604187284980595544285993653407407620431447931266302049249484893964773583656244140556583966584854184846413883753014552449106123400446862552876350962284600737071612227784243770001151679075083875613006833481551434248545485323124671223693623105979897575133913629882674075352803453404062258500378624626631793808590365235214351470188)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4833217762395335503453115126788,35977503702122992078713138280732421869638664,28052094519704157749233610829360390786532839853733799921040956956291994657,64551381168808963453445864526886,4991683760158820886944415487015,25151445798269497118827035401327657,300704310040997758110783451658879132793821041706,302755760807913922072908794196983569238473151539,128386078372599272504,302755760813230834056048457688598797479594529858,4575714142308998702820921644165,124314375698778887304,147385455753,559878120757249813249022404493907089,302756109267691473080174707675812035851364439200,2177967339659789561440058879420840522781860,4338039321449963725856814863525,4337971620718603565688125330598,40729594276930562691566077723382952,294816913308585673601384171816802850559997613229,274454940333379726998607028,37971137029051781328765050830296245,4833217761362263787724288038070,421294367103650763676086441013646765377083013492206781189237249218,148459984067,123918058931033347269,4912455596463784758257938601158,36348613544293647100473241506714824,303467979844908465599124685,69235813991036703948121926898894,20179945107778075606007592473063120991215790623203366095,8451637449356935600889205968,4437010450196026847613479064785,4199311454362698736779508880594,36347989611633514874268630997570771,244591987919657472651088183427325138132,27585869709377320450984302746440919,30506536735829361033118351235912920,40891873363221060489675868710016218,37970849813664483375029323816408283,34400759437766595860423767918646492,244591987909763624186065901632049550557,36348603640773775629367404450026718,36997413008230420575052420924675295,36347989618887069809970804555551968,36348613544294089912409603643020513,38620193939783666787487944146785507,4912437462133768681051288769765,236621000826574076888484617188686304487,3248480404358026903089244673256,3307908780684086572791647114473,332327446071478709594743429250420479210,3723878398533908756916214699243,3723869935610413541557664486636,4674761435005335321266385851629,4991683760158784831759117456622,4991683760158820886948710454511,3070233958939589854893708088560,288462110706147077643479683010251003121,3723878398533908756920509666547,4516266421989107470946063881460,4516285765982812925730270483701,4654951975344502349295367427318,4654951976229964090230274462967,4654951976229964090227051664632,4635142517454610866996138087673,4635142516864261006841076126970,4991675297235325671585865274619,273838817444890227954842297307277169916,3723878398533872701730916668669,4654951976229946064833425904894,4833208089955706870690890388735,327010534009101211001715308070612407552,3961620920271913868842934473985,3961659608259595000986596545794,3961659608259595000986596676867,4833217762395335503445597885700,4575694797429831507103957062917,4575714140242945341170752361734,4575714142308998702820923479303,4912455596463820795857493038344,4912455596463820787054957565193,4912455596463820795857494086922,4912455596463820795851050587403,27585315112239720600590357585597708,27585275498158020602459598824805645,24443010694355593273983278281930270071191999758,24442929023264137740714336674593275479185659151,1762224018705,1774036620562,1810011362579,1810548299028,1834173502741,1881960846614,1894310384919,5486784809631421341623958738200,44785719597174923942692205560665369,44461201043516497215909049540089114,44947978874004137306083783570953499,44948018492921392918648475729466652,44461379309302662587322272380753181,43812421430149504133847051557016862,44786076203709068153779755927016735,44461557650050641426996599906440480,366887698549772077062344155479580448033,372204610532911740553959383720701826338,364229242558202245316536541359019758883,4736722380576216223084564762222084166948,38803245693227757678421519636638503999542565,146312172838,146312959271,5397653126802873961831221794089,44217812128272677170821682524656939,44217990394058842542234905365321005,44218069622222537542325996582737199,44218168734806821381909232891008305,64551321932919595932099828454708,7883151592712914041070687543,145236923704,145237447993,145238496570,145238627643,145238889788,145239283005,145240069438,43893293574614250444038526504080704,43893333193531506056603218662593858,43893650181148394655126076870432068,359576944572955039761373216648038552902,150606419271,5556109451831402637018309694793,45515886342906384077954306606961995,45515925961823639690518998765475149,45516064608692549449367529447626063,147384407376,147386570065,147387094354,147387553107,5437267208060006130627993769301,44542588175880964269109152603313495,148457887064,148458935641,148459656538,148459722075,148459853148,148460836189,5476881289317138299424765744479,44867027501375695995801217406473569,44867086978116139380684467528078691,148997707108,148998231397,45029465118952888198867122942448999,368881540543449450871699866070000964969,547221897164575450549104420306556266,125539552712201344364,126332283006326478189,69235813992955435547764557419888,2496253717703250935409491043217602962235598355666290,2496253896109212523654515789584606275591287175484788,123125328637445150070,167569803097213810908136255172756776033413218884879630046586,558093268712135992523297119877666172,127989809983096886653,8615846824533484254498002302,118693294010553800063,119053577582696928641,123125280256248845699,166441856444659980896830940301525792470779937002658558219654,36843219267795729181776880734129774940722570,36843219267795768795858137866298572786439566,2512330503322833249877268695927987045485346843366800,554523564621892117937061686239761810,554523564621893003380777224298435988,2512330770931775632244805815478492015518880073094550,2528407556551357946712583468188876098768628560795032,124710789224084608409,125539504332078912923,4586521565243464228630873813984763254174,169727598728043183703011439872702419008615640044442551948706,125503519518209742243,125539552713275217316,4601143073207005451210001295472451392935,4586521565253371375722615702271308928426,8424816474508384708024341933,127125013299914675631,127989761602974455216,8533633080181671171888518578,118296880485785015732,119053577583770801590,119089610778836276664,120710959421247788473,35977481770104450542845645762856848493483450,7991968198422224904444122556,298652494480750430936324188735212009686258783679,120711007801370219970,543652193074331871110774166021543364,36472992052585609469737219363277668569781704,2967424424514961720574726897470906058249675,3010980567480841843898038847222172389316046,4476666850645769824497083454928,4476665639506340921022762554834,281816538773390250736617320422144316884,362231181011123784804736582377740342743,372865004977403111787967038859983099354,367548092994263448296351810618861721053,304413576891686010984105447355374999008,38620203875944978200125131056846306,38620203875945421084130091742369252,34401264526975211570229864595396070,34401264526975211570229864594413032,34400789154372610601545474997753322,32291636405231357677767748917237228,38782482959815263049621658670044654,38782453216613175334817897112245744,38782482959815263049639263740990962,36348613544294975356125141701498356,36348613544294975410179333151954422,36835133924360283479665662222243320,37808897577396936539983683141572090,34238985495089327422093531833013755,40729594281769365617581106336044541,38782482959815115313539482408293887]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 495511914901064928921460392185901903980000747251962984107967635225703267624410114593779332739076035305988054781714253785567965550214086281594768986563061900723046306790661739913521959511298976255708507682882279281651365769335201765497491825119717448514298947339685078905642013785177500491042256150276679270848515517395883787391740405937060215113245589502387771694130597495313758604204859447846786603965080426504502964607140140570207844520532566228897521958301710055843812677621629237951623874368692343337858851926742729752495029749857561904407767890921206573303262599404805366469627438619958482941758633399410564063097028695485450887936228249512686142901833526455421416592742582637512800056109790441153774224402536210931505210872615671934524617340997796504324647416550993775687919314945154137345098926370546208730925898994372639931803808009755410356041029807376547090059125971964918451411336520182807491978007360331951896820055392166373344711774222331069395772998438597283040382767333671607828695257491605452465777444815545683596652963602515352238646849631070539671159559299934693568181102197339255571921030429410647010172008619956326531634740541623802734606102540202547389299736066830650097492918378088993318734633042320685933319474812685411541723526732962901549712045740836186933470016750062914322471055051756633653724196286476310545885403258550192080876915788603965091884918935465804831264166659255468828919411681247637276800070343427605011215033065597345531323108596527356142304816857995917034851387735516285641120293445378320846519386955784667048243141715990709894529866692610990583920363035311146516970810804149346685101858912746356112299275300478222505883927648085746613616778548344933031176484371704448839354208392200294265968624527044744380952223515851921596038393285872055719517286241917442727066232249282742903079116738799497934706652242867742095355461911450531107178767337988873343696554075872907373366569847471370338261435731368173885563180120996524219085399875651328640345224136182907774915898137985699034544132189601327789718671038804041458459938780321924657690166739759350072506954411663850156312596667296543535429671790347707938265629131013463391297853538895732608702829975513763674722346028872471056861698454777228669602161478111896585193801086695340446328102856823944486835302943171203874579696848355327048021523183169777176468437306489765692038600764590060237164064746900519536769065409200129722364415614677724166390602981506257321909709669039624057965466177530689899480767199071823920964168331400515593626541444833023157177632905962834801511859718878113331956919974666477764049131798291169584074003089967528419140865119455794186103230930649917137563371073444725427688618433556312167116635478178041696636265819892900931382705080357507386557932900430383220109192971207720378344188380824939616912631274594001404115605259913596913681162545280739800743658553837562666472846056680908287433476964353173591005654923533004495722961264081929706952290745504124596123194492720848225896638158054876454212568309506383138698836966106525066197632499056470978761931474431994246404776734890663560520054373436689526090995217201945046989970318618871562241778905920776852860037104818735191660929587472929033072767803504181928492262256871095137163786781808811465221392103105309098299988109149753944708677967205459951972747522489887071711428529462057808556794164185994140996777802077811920878991498128785304180440947369023116012783675784556274358616725188054887097276567994049005996517195953099526001575699505510312140661094723320810926841192583691433284674682044527921404355582147806802119323863179513187074197399094558186850970768732402181915872026359716101721579438584436224034504455710528503859580634116262934657543490207778271733643759432135938735783747784672)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36835133924361464071286379633546753,40729594281769365617581106337093123,40729594281769217737377141439010308,40729564567581497429406656335910406,3016409130152912936394855333744603726452234,3049097510704993905522597597623754572600844,2940207153290293597214317723245588744934926,3005544026357473576047363135114132470994448,3049100169323353699370675084865398802060818,2983765954874533514385707160238499305461268,2940209811908653391062395210487232974394902,38803229741518084215638617454737763683702296,2967408469316297797656129390274429104002587,362234994638955640049776236956856423966,2967429742643968674291387691840130201851425,2967432401262328468139465179081774431311396,2836744687442572381413774947629590805648935,372868818605234967033006693439099180586,2989207814126987973786964487987984642774573,40242806535668758144696185444013615,169496124042916973231889784417352586801,138254397739697641925968771811759232563,271180767448147772599634829572731311668,580742664059039583790544109832802394637362525656421941,10750184348445281331092560629594995633027028534,1132582020774673485057561870645615002916408,10125670902153028503013621106435640741012280890,78929162227644550053635273042151728061809953347131,51427535046832368612803519966610141151365862663715139806041660,162077201377161920791138766925363422739668145227328001250885,294816913308585673601457916586947248119007516235,15659832777078005272823424329455185,307068544041378742125519545134162089554,269850890078505622205132797574035641939,34400878286055439148925267734697556,227086119329023653512808891021439961092497234771832812801164229852270489081444,6183161699317007378524621246236844685546866389237304326996909158079142069802603,2447661063330048512720323292452462393105861654451822,19721992341941682805469672339437155862404489917459699316,4331965722258202627208587964369940354681,1860289492856267415904474755396263330694221672332254779119522684092153186857621133,4393631044447306821267556670860109387406,10727094632424679361519904183590080407285403226824058755979422045850,8533844406189608695457748640,271177440578341782070598846770808886946,6182239734909627674971512179830732210868378165243252903243589577715577834804911,69691375927705657841269740213937,271180036964486970131713954655714940594,20185910958844420890898375015433897748083598529795298995,1363652269184004820646940983282568314994209098195020505346578103,35977477115859324214770964255267882587494084,1051738321682768973371084,1200322533848503397653905543565075848527577961305216725,568949567110239497726448377653204694,1372490428427429267162421774790444709308081214660825865940735703,20712726763467240511305871855575410584421660796660061916,8478009210553279853588747999,2554350861391875654152300898329884454935702467024613,565379863012743101186143503030163174,567164715056655078543100153860986600,64551342483182735785312273929961,4601143073207005451210001302069521159914,4601143073197098295116248308012542858987,6221138639887897200126367322499634903579247996216407204639540387363948207380207,69909257002875334939249959606001,8615847119681389467405227762,291121621600943313329662244648699139838,1860309399481324294619682519183820299212466210365311235143682480165844188226393891,766340952358637873495170495217306495788148610810517285,168599646088449903547067061601229527241760345913730736953129,68344497162750221343874805241644,20182235281423706842911989988146399402380366946720913202,7965372125988961606546855731,308643157537002692797852357433053401491422943031,565232676908339335781865885956937555,36711272118320581805234073710489597460453208,118693197253530556249,8534839054684247048303482719,536331471165347983835383557687187297,36711272116292271491197582010808023451277159,3724005336778040008708384888680,35536604094595250968443156842616682,70580908382810644895949970020205,20718694437217863688759314286579466439099490160869480308,40242836246231324307301269732038517,559878120758468183801602772959041403,1393962083591657975272665940582864705296253,1955792285838757338898731610012306488733260251144779416860544543048379061294820943181267343234,921583393740017716968623663009964985674206869604007891071156459413,10276085630602449286735341075168599211887876543000276114016111517888332479907035670697268020987785906712483740,359576782283967649014792691971842217886,379121305206972469812660325213777241663897925326219685927372919635177575347220878402083499456447022696383861732157551354099537863,508661710036597044859603066353457342068593482449315037727636432340136007750180120864702207391092311685164492986219079761691332707174655534721220581885522786470813505509,516033517171992866733566165918914669452324713088443031821549842320207187840191536749588262994284675582611815877033565678098978614551523995346065150639285681327467927535,5538381772387666377196881734942036816985719423515603138988830759932257777880463513316715464260610679951025237048771319807]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 130432214990457554866357853570863568481411158992674232418704545544770721581471966656119084356047855986412672825597744707658526447792459440674935965713165882072424006589250263116952282461895598812615108718592298356540124366721008148274438986618513621312481493153963134478204102702135131477845781226853141446636096680669663717430703250204410530269650644909683208755819855931722100655021014076586959692472056809748151999315084153983135480883124433936546416634785628340529738641151963703934890344799499277806604784357113628670764127473903329636874389033529348757099195377970382195745036350102349132370687127546608052612683851115279856419108535072015078047992543698950005723928159318171159415904705258288184772135656220832751319261991540009153776238606848338131153256236613205868830679782821071149691606023631638608375064816368109736577138485818840663810588053111208441259753988590913057056287801666983521489439668197255645723298229241599920198630066996072632382911423505394953251170360322130104241955322627832810779405318937419935409639345918005655318228378356132343027133280065626034914168703107134352018489716063330199069816161282821671122120396629942661448513779582967531007522284445099155945204188214036250947181521270552331686466295592966433142760102514591709518160186457356042583592793638333709836984119126010224655250397619763224031893134739285896449158829564219950238942453158250666414751431391202839154531705972680044930123961253083927395955319790542615058343831809406922332821368694598236478795183144492770107381786243637546914911849558228897797621390961139761932724294895102602858097543169600116935358237181714993514232401223073016371060156186130229157238540858540711024584925230688652771605948844657651806675249451496317947888119012099871165383728091361241504910373353401292345956352117833263558404001922749972281075232024136985929627137106538210471200619094510689635482606755818318786375013216482403712477466458494253179022915043891928974571446032572556470496642870736051007373273556913552184117168025721446221283980601647560260889928601890389113512811323937886439641651405220500335441081460471553349568072840753579015011342147636998290748725025685040118840446878074610118335595568558293188617799114210364393600116283815680162806477709738522720183607867478590427096354807046236661184208582831019808630283595878776753367900839146424687971350102075264507533780625051023899163526891787911264821410860012970301309416591495447723390902519455381803153627114465216325000790616790721750922952762664707031780529459371227228379794529549935515279113193728613832649861102819025833211837051499450019870218700267471183486402237590065998053880591365205866576420837698692587545675209114163086344804856333864200316280269616310053082192377796831866533866988896791883928438790587629384268786741996296230838703219128738803739146831905279915660046946906387532609767737884875360665846817957852341202423652628971258150622615096223609143955342283299113855664151936287456205656773296049579966428296377259824626595390420587353352659803545902014809676080374548400693610909819323866092112085800801249684752877432936226458031016619142980874275698)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8378039824460105300564175445272421680684568055429792795742406964948446176578426323037978380834927,319035409532231173865219988900522498161,319035409532248099564780566822859577459,36472992052585668895694808339989382037313652,19784816082871082288658119778949015656727912383118415991,559878120776602071095822210579634296,44866611522087620568610942036580474,297767842768886324823196557418796849275,8425041082045989695397927036,44217574414771062262949809348253822,281815159004983351772886099363722729599,8424816769656296485252339840,8478009210553350222332926083,771894695271937914951000425191825002416707146576729470042688356195888109707,6261846796260381300848203674203179444807825785519301733186057545349623137278098,4601143073197098299838614790882188073107,529029348126754341461529853155186836,4333299087964585534618404165182371764374,1041729107541934894618779,1048517509358860717889692,69909257002875335211928843458718,294817087559744044178730406011473576973830297779,8507248038050211569595914423,38803245693227757678421519348375142498998456,8507248038050141200851736762,38803245693227757678420338630653635521321148,124710595710038120645,567245862637950685594807562069448915,414883085585450120975655133857314713231521780167809695364968738895696592866752212342997,1354808666516445528244528847147721310795185850805577399652161754,38067225435891838160488710591369944214870249,764385595246623956326301186012356093910654945680446455614062238977377802483,38052336018707760306750025648216310,308768000409546273543840592496211931698878585087,36348613544293647100473243922864387,570911811031784087508575155484432646,2613538739826811746591923024111490684688647,5437342174301557785908100208904,225978901399467791160198382917081766153,6277823168045916926623985459553905235128836810283294660878,2733314809345045519906400324229682629941521,826125247770747126568849423823079956092290966697932194956289251603,567244535351039773902231640913811732,567244971105933602356088405405538581,570911811031784087796875900380322070,93547479394389131798459367353554177301649829140766,38803245692984348953718776664379711219472671,38803245692984348953718776105847593370556705,570911811031785120832558426624694562,2444734753725736317776385993259233131206947,2513356830341779156663386094637692055063538621585701,297767842669851121237554199064190032166,2967432401262328474184832146917868686907688,37484279970400741530523988909988137,232516524942037606788276883327882088757853436757598970614372629026392728770859,232516524834174776628070610371355048229903274686461414639403694200810190772525,570911811031785120832488057880516912,570911811031784087796805531636144435,16876757536584184805416109840308532,1390409297895885779091856248346928763092511187224091139858602300,10750195240802875717249189663365845424049068369,570977825789833797331625842996746579,303082401695424491688854906256226359637,8533845291507447745933613399,70581019604872646338391249361242,169746999704830523150422763915429250915628219436674710608220,573443287033259044830384347939776844488282388498829287025763331922607301385814331209346409963636681447778,359574185521437903057280810150525868387,1390409297907858400504871005052853388856204234853281336022636904,319035490661869588324327663928788130154,45516262685144202132097401504143725,2221512845718361208706400057644283050334574,317868653718875396469029431593271702896078854514,1390563038001208061875337503702312178701304867417244540237617530,154937015138809254694170919531910883788521989446013,2448310105421591522822909815767731923800225513642369,317620749647430401280254053907594785046408110313495454198063176071,52141868038040381230617243817935672779440920806804923172225986282893147431432722830,281815159004980933183323050761953778063,174754531312855048850378423954108767969819601805098507278737,38771818948699892315316913005776631285395900759881396379195803,220668398984575424452448907742681635236,38803229741518044597930287319503132826180005,88065599320100354073239816266269853642665763117479,90988825705659984759843894181751026824850224290217,1860289493077082859079964265334692153704471228077317018636583634593144734092466605,679528484469175005624969197041256467855671420168968622,112491940957224730096798499366592459399173288020011601360492978,2463369306442440060892648338367346337941002372880819,528804409455347000355622547974363572,36961721270170226414494044546651421258389942,7880733741073656191928867255,4391781955624184819130839045767553980859,311810386104683416773501146569926058254933203395,313862054662939795986257278021062068255519807948,4763902791749575162863155681741,291119349327285688964126331932235635152,271180767418438420582623331999615293906,300704261041001535493537171459701390906553899475,2463368236023018706786681252015884887892671095478742,2967429076082324603288062675563905038326231,36429030089346940816746071636842968,1363491687976698190085748740128874362769271846541174019452934621,1363652244493477639365514726259573240770041093293687685465086441,40323728131241499334022461970913770,34400957517845468795921689612589548,291119349327285688964126331931430328814,578199039156478248738738522048010736,578199039156478248756772711766792697,34400957528725801172453352184945146,8615833542823565050775149052,302790409756201349773060059964295500717082384894,2463370778460417175044301955275642994768486479272447]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 332971841651295313469330102336158452055170228771367512648097673239367752115448370338062227706731136429292044819198565043525488745290258311114261607852104095081306306515648976318109921745063756575070579928212905590148971108159626181620071692806758957467881502485649749972923464188886740091720536608850321143880376541671311742124957975859533200190920046081631100896797254790288209593447193759085712137149265075853731014305315939865126469027287567090870026847793838416140137081601474033801747379211838617322609826404960130290235729668175136780532747787872237881244169968535618569164298583247229581332375698190069464398813185822688543039659724429714785754454830845731842804091375026226608245445166068325877533014260012053036131451690317826929031506007364778358733574483168844017620247658947780330799110673826005385106745550718761349816992165448260501799555885276484221469174760392361150424113097389211813370891979355321621248432637683420180056629675152059558848172511103337776436311294223872454947649425902617337248905399220617603587863452429465644693537092150403231213768681281784827483036962555878377616946695981652886499886193061891004773566153583633260760131368940277154101094343985161116365153152037832820790125684370921745740425791434517188879381823759941479725155658561483026605165839709625963265880306678625693677386685266350979975548885118550399343818496113725270132075574204650783171222708994620983789236888551642246343564989497044757874804867227437467213813597653651798472831150333110045045099693837535169821957367470057528946660313619855930704562278998972445173934071434628710141401339665963787053375979676352164549876908558319499565383507700002359842560432898282273344903879124212674622694375047060093760713004893000241373261556010239123330675178556681839277146189070035315953486616938139682576723948388513115189499540829791377535625692949518440584931173726671761998997614899779906100326314482933352860725879063226441778248676738460689350662128877652042072271898843582173461828607318606369332785271691907031667103858628646468602683029683540645344256337128898569142040191721850289619371365178378015460215336253513417219878188599649995519037986824408477602166294599721531024379607498361977796278104644775550370810727944988748012777979103103391517471811492778071403626608700048433515586781721448294641549696953741660266665830111594489371275608796961989396961322566319316704851642637386801661165947286508418629739652326663491938075045849387234056161781831289717892371994147833062293439919217952165779160997647250118494138118849222021396552928006474175913250649350196013281871044597158053157667421349938910198619906456831126258514057591952048789703747311729685071460467000863411878194810077516345158583813291205514675387847376528748757070948924600742379886654855642503819930004574651836572883506817183136781777124030945104021509806407592191120025210342755742837590817364298562417084577042032074204567657767581408586689712326636191167581785393893231418971657581536549936051472918147367031492770541672065568587621744455395234096887900098888864877709429165250407952875701743290296703869063751979443359050462286800428591834732529829803701991617975431996358009983535678952220230351202590761711243279929146722737827424036482913919111277632537109524361829463364932529575240)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [536331471165347834514038716812335618,4331966777151479587148907540714623179269,2415422169085840038636277092699420677207056818739721,1619390228035835811047954692785619718929309918994471455,8451637450077722649916709424,69909260629505039908664060516915,11419293828651806340417814676939904665444063796,8533844848983805534307719748,528804429267223776993679060678842961,4511928703728337118676194852062971927166,70525527829329400624911123579345388131794134243975,316376710151746098447103398175438641800,8507037007568299095548762762,13757311338027131986204800709333045023496250498891038497420,673541077636455971288168831961857097387327856537508494,36429743221399931334603841064671903,82218433050345356925466553578545707177022004665011,578199712603116866558250497722915508,4391782523769341850012572202954376977164,13560789731515960567337032484605859754363888809490180872974,1436888499675966909145690687282705181428557788778339092,4736724327786591513478630894235364531016,1040427758363169056527750053056441887430370159780809447778691076493197563033084537884669236689367497924893586070458,8615837084598515163938790331,37212286064288032692953225855205247503408062,1050648615683400778301620108393380505811773629483131151058549626198750479861403134589905433898754216084441703488448,1057562725047086943324526739270328314020367638907117244757911890818941303231340541847462563749998975146167720057795,37731153500124555374188794899754241231751772586491281870564514344610539791674928181435760830237784086700319939528,8451637450077652281172532170,559878120757253355600389289494289358,4453598765664889211439053914544022592474,1040542800307507281006621478407853626163088282906003528962275742390962668902398821028060421868136915209321504152539,1390007563465621610107799419349219706599779510460950777081994216,120895461284068984660774471970052674737701610580667224911496922750439590470955841829646081790193524923540020205,120491805527654732074730967492479507436121415142573607433719107114707492044764268503425758524846142802706406382,980154761518865501996051365530440740775698629974678881716214667391340244236655496675712196577901923958576751156208,128656660600579386656065489879754936945357186504012688234224923382924937483639274420155024573918190246840867837,20319903621564224115553362558265374783680666598505552895]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 72205316518768641693216074347231029511797335863718446328368584262918021420734446448308916501740488002604647249642908833656356925716391944404890692701424534848127429325829592423733872383626393561263521545399041116178347749026935084660305311245250709271005110998320881428283114213855448810153078135490008840165416105909492443443169628874648880550902216797209845462098353722154050115000804972799014542518842857421469348998071562503753720117059173009240143171127132532442260622324999190930384559984913309794626921593909423249415780588205158812973981983118303980059422403624798053131899212969870353137363995209241236951569027010193895768990198022508366947741233124127639794492769665414774403231987864864679167704335459305939278128442694175278647907055638821783295615173119659180548618309544424003989612069532358884292443837848642557654859412975002572185901463387604325118378846223708729487560050581471619291444177750386283776920169978826810154667421198517558112280943691603952359404514700956431198242585162214951511598915800044743116958561868363713714493861172770391057147101934697461619958850937640211890748611413443420870233500059946066005058691650395666345198072067519740233711206608009469894933031277614121724015029626716743220793178689779007903695858361828693900595474121394519388297666348702551500472381022396997600310161882603782592851846036062610901166252496223074909240880323097991417022647588478891927522699858213782601468349340583557828429548400032180612327487663604002334135672976014784088543857499383304536851920255382735364021858310500184066526630835651052636316776687967792166014653617667364619635010331685121900851198098097822344017275327440744224526769571579214615092220475273723131416930978665861116582749808441167355501681371766947857448419991933011666068283476159719020099457693603081259813496498588202804468091878367122443949767171186498871803576967455334809252434393744999584338702945420295285637897259974143977169403848107003913861037280702974320221657169324663426063918489676629657505876433827779094954950301991165533911022120796045316577639796706822317666598389022755511136740929754017634427126207055421600456022935995776116988744436458436986276608647160066839532786322317241980097355320173148543276090091191225664831649533290980136140170355024858079188210604341917953033978168825145846058215702287058314514807139537416831957599971216153592281120041399374365019312864262326637732391162436420769903243000779533875795039838578076810433724598121030319310699676552214353744269802129459562822526410629471587689764472795464431258410585325773336179301125210938095702919798357275002637095245692479959283734902867029665156933359763616544955944072773433695662669601291663370082496658138419471310509834838468443016535802437127336114552540002477123675239256822526346551368601707641969619531175028651410138554734904904013809149254952576273827707330223875301600972166294342037483918851272372131206599893334678444295689528481699935263262934200938499575233318263227487686972989860148123495859807012750940387989883486492261)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [166441856442468040781951750504012983736483343629756380847108,4601143073355558255924246935057416068102,744729421650964429752416716415099130692991454583355753327231521842293480458,2497266305552110165917420495691206671010538245430285,36348613619248818948144110744542222,310328529950106646711366546872083421777946972699127323049718297709254279251786175220364746805964154925748662546045970,40242836260739172552873922518227987,8151539913789796376506342422,36348544258338844324355649970379800,1484768754816504719983741172768680247706303097623518245,36429743221399931334621433250716710,34401264523347696187571032771796007,249909548930010604531152761171725687871,297767842471780715394705291442469248070,297767842154857184857697456816582466638,1312278362847324381236884788419064780299343,4736724327756878534389499069343697640528,218001829662727834747757170540064906322,4209305655330424498022870948947,2983752657563914079525605433753552681409620,572763808951891156921604470799703288,4824324571458805870954524002591654363860915151273337552492725622049252807274893902956859173033596507569515436235637104209626766587,1037271317131921024702841388570621238502999456593975917663127735589280973633753029258876208450860877382127448071424,8524180129313305565022507385043054153782850941117175236418897861236945735191094487165124046127808967680884321384766721,8690642723121028798509456431932888534575512531835028734069200557347195703277586960254344348108872373979690706627828994,8580824120582029769497996543429207267049327115366864439183394939404481233710684303457601214110867552919271706172955907,368942857983463331987627281093364421298734516626608951812821461579034004512934173384400367163903095131711930468801931790400986372,69821924937818958325815817164056513918714067495028317547310876413793348160954641423328448715247974276356518346307319995653,8029427806362512589891907217972339595096544436284811549013227107893630059988000976630998693646248602021680733820656902,368943106131682348102526690444925674764550707890478016324953563547967812217268681150132527724705315771387700812571866910150466824,366235420883517489841219645343223444585413562309056320450763642082523846096364749877632552718744241964651967208117371234536234249,370973870067805991798506974271202347398903567076544288230596004647050786807946629604507508979176121126439501015912738666861141258,373681555315970850059814019372904577578040712657965984104785926112494752928850560877007483985137194933175234620367234342475373835,375712319252094493755794303199181250212393571844032256010428367211577727519528509331382465239608000288227034823708106099186048268,370973621919586975683607564919641093933087375812675223718463902678116979103612121838775348418373900486763730672142803547111660813,294861819739838462502290503202071885714492857614,366235172735298473726320235991662191119597371045187255938631540113590038392030242111900392157942021324976196864347436114786753807,379773598976122765032855461500173342015283098952295735309581147440809868996549898474400267187747390358654864886619914492857916689,1071090330323864222717170143529127446408099051717707043792260139894035631350076917283048780200850702778076084935954,8663553843824311616195173447678266665759686820033811739711626457012180681114404842310907645985096157054393035289369875,69610099752657686854724193338500276134465587803504181845397903413963154916446526031131924616606521085968722185353104039188,1037271317131926493130026523026810150095367178077482566702710292076776333834071780241373855828571513512049049181464,69821924937818921629841789278752412197509151052670756657057684080895518087174480946311643222119389320372698965605427027225,771894695273584022821166159317105730113322145615431612933539557299741367578,980154761518861400133289456313535583549131931318187781085295379894958939776824460348579160297439513631568265583899,70980021319674951453297854340834977949922552656287518164645911771366085531932553610379397387068736678051164587532402924828,6277865078067270615256145788635053585886924671249280310561,1393962082617963640831665121889069945691444,89103281982357760738529805359459007383235196588010516800577274204233015,366235668769406557216079501552809950035886088780596715485509647207339594220401094040720167344421132520291358130001131396264992082,25168182862600164580844603540927002967975663223661776692524167875499856706377123881126473573944312197616840666003334558887955705930816883,37731153500126742624913580398294795782912100984767875774099608059327719549019925336754844671958492662544220659141,3287321832160216991778426122509482613348448010006537272816949354101843058091776234320141774,2532112090638060334707327864379364968836435497969876028518907377638690943945316675964528924937326443354518972526644796882,11390232968363096302320486386458039291161611644193141370708941708755,15239491527289119227684345620356327990813261144324491341408282422646865357641141558741,34401264547526950503678560564977110,11770990589345520919721498110299158686676892634053702852055,127019584194306413899709094952286982674266291365203710903065052301802553408747756661722944129079688676889435610,1050921322337832901419269832773511348389484701225940904296637187334568078476886564266153244397439184282956651929053,20743142941815680477815857432955988657406815804109035152763223378027977800425882614599364663507166314369883978762261754912223,36654863282286227709680753580777812676165353253555292872943156149720475562761508659266185618008175923845714128390233635538787639598564,37021666347102724670887714702704435813545591187303257554254141731607481940813184279715371963224946993717035565021618384248297,24130805712739445265558306066710844302934515181,8248601466068532256991327086389264493120229926075181726827181913154262672048364946513189364100640729323793203851271671,406687451197281207554195335474060958041766737464868624617122053968491093012977060781561,319035490404365969270594248643567427067,319674148478021377498112679334557081215250120578806468763850455916833051138471299309618225831433071542566605184824528244229516383869836799]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 15792756206377192749587450280879770238309616383833059955737854974407832421939280282927540955647718047518535507342014290694265264238913566977854474503896077699777308622882886250079804954298134818998756536744283725856841463919310168733469249153621874207963811194567416734156294521045438055755951570434548736735495696975913788157769860692767896843252094391910711406001637395346969752750586015710097427032235337686196869322413319048551508553278364378122080206059727307173159736420449248145475046104615517286496723967022021283435759804915667149927730910501954603017819337596249826964333149223073409819289785908888064151252228835738281924206882471817493107699105008134899773578523834811065829781968338344641359682100892404275925651162199449367611296968644915949041551786006154928777822446509820063608979545350914904764172921346913449794014844286165845820452700036766679606974617822558214241514166215897972214028428171235986867932586703869197168558659616128142945800096521821297400140379682307284990978213304687724627357029149466853140112677377975654534283292924899911983081646625256142660188109864692199704834600978437040859661336112660262827764346269787429797291586541564807302799130933728859116260143601574266337897092766659732247884721330408435342462910914085594559960763944217730509520995751790242747720415246674734058791982452204017157089368701230920801129883062223152050387011484092464532986179316365355649253725193725400754863457480367735219567490116260002650995903897837703198965602214461308348804364652967673028225569660820513726527548233845335393100225568296183440412429547523226333351866484356718037890582930887830076932081109210859052276023729422635295943141881891427910186571340560877004265520138595312175963936381280097089391833051669932376454485200318711428092175859154918586352452677311858479141148967535206361797513137959092756735679348450966017756923168885171711365011171491402088776737296992957330915800686668316648949852001009307732419265375583339891580411569328686642876929573133673496568172697003803521557795916061597085948347449019523343776769921647115704384386622246602362822824353347109497527814435571584289000844981003852778755031539533711975763895075071661285454849420996932786027755638807335982764653719629134611754580860352988567160446101745377210867887667444120326394509942199474593908986804615311524812498951509182340285193962123692487040017714696621510223226830882129570827741634727302061172020604015917999574741580290720338392865754998307603002256045943228843197519877854870170899357967670161169778882386480342713903660301693319041566498562980621622632464224205733456300199739744388873896268241356321834373433593568483215842054846369720722121738710923835842274249799892086540168289761518981545955032296683695391982118137541139389829096480114324795039150549845226193509761772217401171796431927769070117637543929532573680346969672143251427913973752919515452368332926288201609819880663914652619984436831801884479287850647481628092742809980394887264235824937130678728157546607619531349270114857538226797069708657895307219450983616053878141024542412311158996370852528)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [739760164281281049956704201897063171910094783202304150241851643409878588930,27585315107403574456169878897958403,67572543208079153600571203437515413572604758897198425237677851907033938322683248186927225590160519256270330186894791515658,67572543208079006807700801104227453637837690441360437145031963147809181833551320359203185813199299630304623254305171938834,37731153500126742624913573932971164844026371536734511618701861706307956370351565649154196222247970112997697887804,4277160454942871040287698928932935845694294672359509387492734456031919734514899811925460560478072724034101763408926973504,911710366371558578344255722022646085599732130893665330401622564423,309095714189216347810672785091852496854261056421274020103630081615704123319286999074959510287977584143537310498135801,368942858074273877161851780533295967721002248994981636533981088999756642718920537060943792391399336766759951485153689003645574933,577682816838669132854763145295653775521631466350457575699220099663866694951046639703424765090506663699980895592245924976500627,20743062246506990243574443944812004022243302390984204279878217798587505313689911535543540321973167526311865019876399384731554,577682816838669132854754183855560719158265561416981186623184400623441636457193344196697111183662587857828831023223164991807418,6441379214500778595255180173217046034911663931198382086197461146132036196174029883095400928816309119301119723937920600473004133494207671896729089975038346175355973378047]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 301851226504077916225946101209619316477867979632887339568719845233572019950447189487366998006772231137954537936511931449246033094821124849256671640692641027049599061995112605731859524482139781011977045322355414574070903009122440564339880644829312130378533248855399419900039756726956296693538970690720775323276042150992916365221386458706323184157367906106729521812566936230574777030496875775612224754410233431020990625484612713680869401795279976272170528682914866811361324371536573609928019567738593359858213788349523904678171468631897241409370206415061231123903614798165929649866887520568443879606498305954165946574285181678000808330340254207484317747731170850376358255673504770291456281657514768081111302545851490512188629624548596084144708041875485883551170155157545541629368035891145811394532863330606174189841214125628128478988294946858006925406148495418209266595611318094387089202669858287379435363869995056466623834355620745733536863594423485315722949796394298473590075627485308658512549969960902504577795373022008980747478058403965108634085797940217915354426716852565165027812963627380835995882346045614258609438376853888668299955310599315250646201145819502423804950049952397390265553129836137037249725028213916659617462718480372759658665649592217957521283883654623265711373264543370166206207925724164461028984220326259043016054953277057289603822886861896799224766490363275988431485901220120952448109698272386422483592496149463826251559771770791713092095955724619871631130060256670235115969223078461399200356407963464453672608380544974912035459325647537599897723267873760202160151774927021689605546246542977486856083782992876646978925347395296580952435610133735588329643192774174702382667263961631710826584031222528963268616563005542003645928015326620338945574185676703783559068669804953835161033229000051150689256431849021944296497301420708828194593844887555017818257866640762448057932090913420275211000389466778981930192459611752618555690291058932160653872043617790139833325485602318262455332938074747153439484892512760837422663973497997090845348009916940772984681273114947293336191344927286750240443231538762334293022121679087628932865859589053823289143079588510646110854039521286997819421474650134574982338974438536963998966247887547728234278606147289209259978714792159900723470665468906424992441212735852727227597085593888954655670604054377649281171705976161408492227859490211810863624161719183667529576693823226426759813556910699390851101139166686130351511397689768967361320512206269431895444477236882846394859244514979302607900816180634838385560066773579589361264011220547104284429965940859214441015764283226128963658773086908182320120755919438108400848962488790928650699385810601805806370732661621514221848630269251472165950919085790866603669478)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4605853698745940261830270255489644145999312931730287062775938479406765534605684925054028250392926230918832508,127005341597066535167705698835137434347983659711811525825133859418566353012855565358344611215678899752521539965,127812653109895040339792707790283768951144050587998760780689490690030549865238712010785257746373663994188767614,11403541431752617907863059217762998995195345163169658089105663853455737534733219917753724105453729460640247256109655446740356587405287829,1508733727914708989287895327388616646066744355712606614,165362955629878871628151042077742649496908883304676686143896,588838146411231290790068420144675773297459333524919770580858434242520807354067482140761776765042092290014060286591754420986271,69610100987427435173894751233673594702427423317449873055873584394913043243477568634166361972608034540811488595892089495974,536331471165348278983293135086526888,24577643051377483257610922294013580623304497706848291845339607122203843947218831958193676292399578402269968432817364587604441315890274732,2532094851959827714913190552122142202919112837580597504873695649159910102553585645804869565788715853519361212234772619697,3724005335744968292979558850994,373681637937877570374458564145374912967420975919537504347779566143944858310659387028520794897860347567600368956576762736832258522,1038482426398829167845851,536106215561946001923035926271992285,227086119733431081043026703539582926110134481485811489744487041397012733993438,362235157135993127840170233060392804831,20743132854902093833820120404381378458476928740520623342056452803746386793926544200448709756222824124795732566542827097530848,4199335635830786269336103494113,4437086614293658086721343988194,69691383182590831029883487756771,4912451969686127701002370327012,291121621600943313329644225852143149541,291119349317379750798204060474693231078,30506536734620435123429530490544615,36348613582981044359705234965570024,38944762012251705233224636356895209,13731926386379971935644348067210993578853035520065552425450,197679471195780738166527039363599193942356622680555,1393956766192847453664284018181140706140652,1017130215942052630673462823482442123856847889783344152126603942922839152790989946269954060118133032232055312851439,126764632968600560112,69017936546041208619382311559665,362234994638950804198923845641690587635,3054541362014045234644208043032268173386229,294851338995082331103929579269231905245424099830,4199373110760162767775937896952,70000401249177129495896524133356721620257131645049974907747891817172568015391658367582153292585738745,572130919091616143372466075366135211175584325503570788254914387860158535712769736800163887422792685349766022642339574272074239]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3090078010214837209236840633019738273314449600394936214495918447918921775441009821577512019921784678371888955112428006108035189708960680830996701545874454050106317853974714995812299055927436872466150064286834215169365726411457783131771924393436820123340528505393709835350647169675297758546812899731345793196744286740290276263293261071218285951193584816731859878399997295044291025163398261618410370627319727582926948031252097029569948445557169483441678321433347284417518375573198220437376216319992821280227020729821887054036615866368747948771517895747722045183026265793607303121835683726421477367951268152003500617022615592246007117369094146256780372654929807648959065634930405639010429244548892374245814431398382740400362519307973271371390579915217195138315455644877480857360511238842473300958177315261631892970009296235913850198017368696247143791556444757902902416243538086816116082365238812846119541572258489988187139236883256939289189427101929212290639506155573035459769503871132070113794833249794219492173418425527545522730104783710543320818963234438107383448478526609820427407712174163009443366059993458257868278304063456687855536838672196028875832958580936816634339379684282678287669310510664349239987972259151263878046119195910537217943864862396234577975169603559917007318399182244714408293434050632929318018281559503146733178107779445675311947375242633931276253017253937516223346559905875610772173787637997481884604505992746517028027674357790158704916558078881345660491454382237535997583449433119889817373864528402244112817056680982823539713762025101695823196087438546196281826828686059978008696498530337940310972407635833947626884213460869322117312001634203676958993496871393239180347044915130979619890651769716320318912321758862552625139592106248683897612988548263108555417865309775247445105590938088602647840941844609683651058301928928491205761768420107948260077651892650138700780812876228404042889217820488213731406092056136639357542686548593078869264623018878633711876668267872936142951458377655453513337435170477259466829122356218017829053757377501507079298378122747303957045752082558011601413383397842670310274809932387332642376551474695953428129186264817254226699255203364209685418233366720228273672988965547540208063285641914339373851711654116552622673815182925045196142324928084778646613914009474546813974743962014204702324281645639529921275799603363438406443391907728573123686159478454657073731418023553912597300543773714545763771381415017655077863611650371440648780056060298514006451360430265129156981046192135292662903818559921326682540168959380998197304801314873541597031184398424375098122899833215735378839173207722489709785153613703321594054706565653434964156274487241930764659404619323136458521765189279262020570271527958778311150065565334223669881034096038100152506711853868909853128901254748050053127112202818582233989762527922029093976)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8497326630018140506667086098419806690557756410249061632664587503461218517922243401955549921943150053893906467731382785,39149222196315193482619665715509653485935614775267394378237641693900284978111911442602272750878581517241604146034042696958421325947395,4912451969686253803995791794694,8533844848983805534306935304,8691662554417304408201620308823217440748030407962419362109972732287780246160511174903204930942972311765224343503741457,1071090330341788469768079270934507781222459730114747544257309063300703716267409880529067108734330411599323153408534,1071090330323864222717170143529127446408099051771633519747515070547928905837750860422451000669910003858058701283867,45615434318588570602350898943527202900486707353421456089097255795513654054582863334757862015905847656843024366945590904463900,40242836246231619959664590447878686,71879655312726707025409664044109791391094273746350285537416095397573377473633053928391701684853501901785321602758987588133,680953650734942216801866263740982104493437330230092834987949130498354683432524910498509027955058111939905750961332774,758608827018539231082196322205313080197290402059745596361226776357501776385573537786396125262340226685167931375712174813247060455612238962490516672220151634263646767,225106563653102908560078056526195043278061826385606819258129215454591932951065792231939785114100276,2532110859325366652578942096790436201703595690031797289501940131012412973353448453771180961851083064352594698273617453624,4331966939410756416362270932292633469502,2415138681974750735121451410665099680650854066659906,11098628148012979026815271809750250527964435638428422673176260092488,70296009878328202652421850787582697261918626745369680047818503677528046071794100830789114210209243784293578667687787209291,71879659007115891579729187814191990935547794595563447225630331215094128593670525669744559398344858411653638258558815543885,70971833087706938807595054527437854646468911337012473756124999291523674421799201520574327981121404740113296490607216271952,36722161153980922201277072979485267897459281,300827944157460410707035165669212343557439988307,4671454717468771147471214582872749446962318261835504683806951921516793325884286502497023258927721699778870020574212618441717817942,4333296491816156267204589899934207156830,66674807898900354950767069646020672933101375144568777353657319813069670365517706478306361725736170754307261955603236495969,1655301149071541764606493035640075980241341581257777764,8665784696443007611333328888143073412555380684737255747543142877953977093295907483992163417329825903735955298533352038,35977523641029815625304011523575891598877287,1060869473037234960755548880851182682443299869608750054660633479736895466296857647681374217311026040656629422203496,39017382294062092603482484912764919837037515167891838474277045067061256299887713799405877329395127344400332832310736378987052433252982,297767842768925011777589798858937836152,69691375927707477293315879182973,309096015041242315514020547030625495010815336493469959838441069010227562260616046179953450715141714588036741868921473,1071212344503995057447341833975056928736805215822117624768846295585358926179838457859739008847449910178193573257858,690804152284040836604936023767012654417526838332019961151229845529617026176993908586243522472565659844132474709975691,2382254761330342204701780135732586274892537961489048,690804152284040836604936023766018007944707265047709196654936203849416113875399213151362594518779340850107407958909593,2532094848803092857601019617141749932154230957884217892342098803493038821894245116130805931892619435878083708403681698460,1393966071032206892333433952576040139661988,93546855033423901963948141558262691513805565305511,11010178381725551038460144660317675635588444486701069476520,35981706056431666090245323666753498179019433,71879662700903629101798948301598840461407734916417251321080081329198039498947642410107765838260782208734673642206619869872,24309140885626566414948165253199162035877814961,1631361387635002802742304345586505555779840617553240758,297767842471780714951893359481869804216,20742921001394936689467552703858851250466582057416792033902491747853062704032699022787424384229126280714622047288015815025339,68470278517257658604151580860606607998383680585317675802154693906194838288042561441090489015649108784916731531026491351740,8359164087264713814927326524438104705619732759068561740745652608401007222547028925242557235784141726062786446297768637,309095563882491048098095475382082377882668731676235611345603218754272661626158539227742618645234498156681940198073022,5497676998130430746614140958432882139960695364615876479247620323593215951217072301114764546379455948407753954964447273663,68258453331945841901824326678450669615027110151547207785840969063983382618549320344492897250444896827006820034127960580800,5578372306820646640040888432557976261033498670641789714023578428485111189405098588446940963669460255640125929088595632833,8579824580436797480734033622350822680474892027767481101885565495806655865736029537647074906520634900742202328608776898,5588459220406923626719231866823613026167599083895028868370573191596598094178601874363463015830710794044172425854114177731,374358228631133698299563680825702147579000565530489405981885129100459180771670497972815319698548477794933864709602057029855322820,8415808078533438019402815682824257818886208933318250943510149686568542721066618741535034403767200311301173831085957829,37731153544924098125535043011242378410353283094325567300298153119037726573489386755162278411692183917633636246214,1047341867726860690011216615825842827268754104847201442308303155762706446133763221246946197133645401710649986360007,8332330728997295148836302334667125873599409106730921872937137336724469063320098120372010895525975329319526954717782728,5538024652475538693327514695495429200497097017628833096635599376039163570311085444780852755024458102023939942026521453257,309093760201832277336927802509095531809010308662424559344856399350886824043609929656948882943876163577244388696367818,4700810827069571751675709573681693433128591761384277505955997144718440059132106084288918597172896532636454046312482054860,671103149185843596998796503716940847514986968696787237817255698827494165291245303280536389345123202023729160714822349,8774371986013095714139762931091652046011036238045837810316475508395328074161503081838794219931682996310878960583025358,560908521613374739175121816842799544128298444896556932863540871981863626439564865904240789637652357267896371526063013733966543,68477996388829160810531813640031557264529463573087015271222871815913730029826830993053144861594050960154107693752727478992,68477996388829160810531540233690959388038917010308625568552202669734868378272277771727343617469151038163704754605599597265,564774613708450772107490075582635869138949395454542532471198562150489050261070549759381740745249618253171825557630841457320658,37901262250019415179863916700117805554558212219109818282863382353996696249708889542854859070834363883411349560655897229293404544934611,68470278517257658590713112407568303726598931261786734968693954099348587211860945544951268266314982599759124980200254841556,37731447119471647975686837940731011910712474281942322959695335386982451982230357040195845634826554453613583901397,4626100989410661734229561051896546815846107705279612207893187424851437697623260703134458417242702955807382296337764055273913295574,588838136321855079125816048017294258165735362670800926587285822382494070955414416289431209964244506038258547634214326358876893,2967432401262328458466435182585465026749153,367550689291269701597495466811256316643,27585275498158020602459598824317701,30506001939687760614737651921855239,8774371986013095715506794634081034498743850129994202877372915458495576965036330657388601983271777673725510067654075153,40242836246231324685605836648915836,70000401249177130527939373128275290546221269645044394061526525063621688680417001041375054807852753789,546200026307794864619936749973465594828560470273029565912349628257356142743673647920746555370736277759690058710358105692152702,25022748391113313944277190477413518030077862783,40242836246231619887554211526124417,36348613544294089912403003083105154,11010205320123730321662732990636512262117062784849701610371,1071090330323864223084325516855595031584942642821557968429310951093876685004135815478086924381634020923460963902344,51428001000315908326980150339729829528811270241782253816882086,7562686336712226272553976057910646300913928514683131599530447865291690,6277859095410808888368182041021480733994882173080503690167,1071090330370905151416390725671754530869849505730328935721359507254403574579939174854409201024281819011854045914074,71880025938147848401647864979012091933744878958203644866620160369730185935255344852355896501380861896936590478816844030955,71879966835138553809929046260078764791946191001794811738356892331284756110268391832737253279981830631660551921895815095285,316376628754707799060971091559032136694,4823782257628058222176356515779976771707281848595684850966231212135290673826943800007517775104182365967771012774871637534976353279]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 143159275635749854440434470114174286998200076266120358319383842465421832762492077398499173807086380594211257086659810223369776731192465890624224462002753757575454214079456173163510168112293699178733814640956994600263738693506603283144011497058589377170468645327447893677698279378494059280684917533947332820555335903366913375971115286831547708085540067123749683438927034293657909222809158594983376735453294857993143120644046370762674934995728817075397217692524487256544104674815740291030567830346378213422654779909985910341229019007806194860052854017321122168871445985539950550304362798585425870840122469499643102358190888002505875027572148709336906983775062487296221026638336391302464330860916203539959009930302169850481436405709685680482881883787697757879523322657760754189032050065625748152869907562925158026393941230150367383536349449611497142505225131276200653405314013928885987936060117752919413015572454249023333889793659481760681994482598039510318367717691204015324577157050382463221677682932567648885857017595482825995621027223362911855069864830537847175613727423529273168342153717940986419692446204649919424617562195461491025331731238764889991266277105513651781624400216194520883483813221924397784574389840934867375419985555752641692013461072272886472407653438233095907820942155761498948390437473127508300384597629534300454500200742154072112005504521851606069118341507945508388739362078805737517958102526226497215388382770061863685317916172242223073341791085833774530129010167919811466720001721274697412573207171294281993606886184862951595798032546044069556466834052108371961604509205796738919178722326159450313227915926181405332867759359593435771226612190347016382927013670745801554454443861628288189516931800732583850657971265592793598433158734638034729342847753228979117052092421163130817328335032038012954229943054777295030747850029032586204403166736442183523193274764309858251968339638713438261714578060381989350443899720367369572425088869779588432040886428034477064221650118100912810666999231669014154207120320160639494716868917875655290567388864672701220191242340711189901029787645546686463988121614819892480559953744904453744734996266057952484193455235794698868712313522638821007121708892621232036046270692218447084327525082498936015824602120692931544262357636035100161636518229207520311483275814585477021280895708077915546597606907075933154134124443063495492573393681619900397326346664163925377424357309013563924119332202913901408125255939594381211220197815890354104653753153151126724748772009779278777634508347816865004678614885291059404232269554187790819591719031126182571111910712873293594357374686163145985553721798620310454390941873866683699961025370602982884645302363544897286516470767740239973208628013639035149263110834631258233538401524384460795440413394940919801847039773802637783800913518167888250469030637162052068083976724851755013877300142736748301176105677855802459303220089452170807711170618142446341597644280264145952970557385739952296500914600915023775353744355579680178149210175435324602141664082392152824407543071727300318528256462115764574213542600479196788495605529740120913667047616715857299891580176908)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [130748331338362331874654558536270440235363653774134160619073604404445811146631972565114881494354624872978687129,547203734058749553899594487627687067,8497326629963096539883324382141146989070506323669944072924548756491516385776957252929426286549469608619263451254072485,69610103450203569577101915104423718780375201613584637349271866332009092530837238452371456905544244739173127100657240745134,1037271317167763229223893184025200866272797455635440902097001269589839819113469853912631130720636762221836146681008,4626777910722728809818839185253359175397883600389546105872452957782942098568200882681689458548978443107234619030731701926515287505,36348613619248818894087720539268564,329669314529127011824483075406943397333,8497326630330056318441735823998878332318840234197623635674658188691403396172012127636361286516471768883712531835758043,362233777308130038105880238570134939101,680953650734942216801866263741976750966256903514403599484242772178555595734119605933389955908844430933930817712399839,38803199170247925010986973952662101699306982,70971833088759251016578083098681177932934996075536516890715146709841449883442067022272750934699322932725496798614955075048,36348613544294089912403001204057577,36348613544294089948449396315563498,294727530658701816853314156280345896836409697772,290802512384164065991721669342482283170977916397,8358188295563679027186659229439490018860798879488211312803109303188216330614618802355748076201477818190240982260360688,8774372437392076608853660621849608268499486644966241098308598867676121343460345695878187362254023616284755575693223409,129500668091263732972338271969226104939570322420026615687760356075819325102039836829524791401462716499492972019,1309459793997153243755817499235100112909764620272317802957874682,2414693425296116872699807508514067983465025661675004,2207215003686092039347412544441506210406470991175398206265195819857865983172044463419492813200648752672559888518927131799591168615934,333656836356254643139224423105104160255]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 478427700037676928703444820335562589586262910682668233578198093488376112707801793141199290372313119709028558824977192219574987632684123662263552789182788318875490443663378136848358624828621956535412771838208295095865942402794254584217716745645350573693331843224310415896355932915751549626098505316891237423288780458385127144238565877364489376760897679517545870701805570476689943025398909209504867675847106100359086542223497001170450898043294175999527232889384555648609732319482933084037284748585777402319493311087873744423167160639307517603889271322149001125915564092914217395676352444584689511442300395613324229959230784558645841785259613709014942161798931251322974640617500154345026498203810199770075073871662831791628903341348436236149606638971347844054081832310485985554741606682645252940924685667484774800572573980828577995548253179855965256259185892385834645164031340982509237295322545852204563072835445302025915400831240175724005962350414360723574908615039821649056996152128559498306392209884209319000792640217370806399938826185316447055747443581690027409039098193867102072480359755134918175041419134954635936556569740947628093955379695670059034409650778418436532267307792670478076667426834820201679144668602563316138030675745853068237904671601269611111295902907513618027861137216351060635241874601998463774657984414732615600307239297130712260609592346994247978195000089361479808862661663823525828851172212292100396168599564694483713653400775432702495102067773315954872715289682616066644537076234846970359405850509848845666533249451639384933785101135895875343439137909437101188126611382657797737901114482380590965141020187419480936815028482835088103380535747679334226879177789277163774947836487975006686526397608480832824758613475726241687184532602600426017515465002177346584387330595926232777749226637230330806372822223315560627089825070079109706378930510126998525207067536155825407050038043525743173570883070601601366791164575503702428661225210479928003661666078399724648584969385645587164148718447967796192407340442366470309956370644418200421443898896365904258349606906390725091026736344725592177745378422025044273243090131048465285019919024597500597933398374924969294897275750486619135316070353361930204923571102961585976816028292313693683351918753543085172671234617730584804258588347084591342780876047421073324736931439531382789617687856345587059803614854291349368410154661341445384256131698990779537603022188368206640936582464254547777959239517505103054196128945976226756345477403640807728344608159751327853588013764148718151779095258594179181880966575035430565669204524052243960116833833728496834458625368370912399667343987460742293573148234991635799598461082386249502115143832521897496540187647194051437787584575002215471520205604840022432056037847628872051975677231315421002769697247876171508350385314118814179464456555572570928229002192486766447728456000886574953)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [37731392075499395319505663168287816669100458771449377293238970432976990116359875571122800529764339850519859275267,1502724033092785000144879726886449908735109491718202887,11630817184183291486862222157599372836035180708907534098359003067198463602097939383381059351049922041634000115111809396205006227161327307,20743062246506989894922333713640642733811468002437609699837017322838638956106379527384414826690616997841198350993238846973652,11419370043260716583817042263760384773703345879,2542211320508136936369205438012553493143597968791534911037867478935435288458072507065137170258864600055566569321867093795,93546855033407952282852396310865188692630110185355,169927744347362881394850662086238786132766437040837241708978196530862755990222494034168944280245051408867419859722215018020841365,553306377998147904238504312389148713159175861834616937089577754911236070092185686357274294805052715472409080045250502025390004,24665936467936823974012618985051144245982177205,4473116773101200749773072334854457194263026525110528319801538330290752255190779812609130703982384401949019806197134944764382259199]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 379990512065202998538242611509179090419862130011916255454103290363102281797048641485308209889758316385290447694274036694099810066408886696340240294572692957346217236458790363013099931299679005368354482682629571782532718221841151364990551055852384721570964822147279795063684406060814574997603672895664545676044813712480849123722073940934335653743659335458194722916742931762047944426342927086594242399167775147662252749182833133525225762989989299802628510099863015509311310139742893406507974548711228022108484210425704795144252463349079971142056557031721747997894257366498903312477083527065334206153167057847403400966421187383139205292871660934694712268765928192590287969541996588690937673508388526036560182499760831042190157613179934118686634880384330924308576195544803536711573993926540056917003936474259157324643976227964499286170430450529741053922281060318541603916834972046843171564070652536859159781688600121761669765259373201898665594427801479546439841350239995100473462477265108803691868953604380112923399533443168084797252133997453863558872484614284001391803275841292892287391753383859386402732168436793885957048805544864346673644366696393313570145339680910755636979277172317343267560552046739642476923131213712422302287656301186440299371601973923601543424809082394684979178325347369632372053026930923613940268855656877853614964544755245650123040055865086485078008539334279940718518428437430425825601005049641925189082095066068316842159603221491631828834451280121421376910575851115891094438800732043094204686014802411556643659987298700650234479473098835180458169429082943437586807618221725276916874598499768847104598360638453441547310535134416232184111743933720929241973018312280580503500344743587073569958953227427627507808642499628718191628187651867099286944498548971792439890415687022701276777170681925783407142150737967600219618771199418599975457458982667642159014466291467329979907077196959915831680191112374658025342460576836270641042061447139719666556164131930958109530800879477344729680156313895642101780228215470494428384531756615074157535458016375618089008659114022011767357728429101748142590240811329261332504608392071820912942217075829937539025571439086138750024824588457392105543308837819157076862558512167962984676731292802642778730432722122926531187944556796328413157774006131143481358375728905748645353374846924375929009417820582323168016397725802145438134968459877726385623046679070653937914322985463245303822616058278414545816197381981153140512421963855982508906741179383776262480429393017284603983962993248732759287218004649724964489435597771731954488434851784315734099413662881876879966200133085581180760424944869835298105068546368798746177292175664780645075945346108578121187889950718688508437037254202925819980298957290694916225531576041755289)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [37731538859410818684082406260825116002664669751608684063230889638662710879423945234150517010951738898563798772105,82973918217932725747861639137076391748116397491338298091283112616391330825380788412670608196281197836787471460795,37731153500122914669106083452463137053677706181386049584301694033279025205593531277166867801266984788768621439457,435120236093905702373046540397062186640943159225430384200326752153943356719266901075390674466117077980434751105896482822412285424119086850531711681583047560776900324267783203327]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 186411395460419467145752933789124109251576720038638135477704358870996411462320031902645761991139970825447634750384876530859203659893708912073244611908559951138900011919169941457887906275331720003951758484647242218869307703506932808623328319052008691997596617982022198654919096388694643379529226014305793880151050271708569252707704271309785423447210137473623186953048590544431366187780291370769109405215034931567115397792968259765377390397653762058687775410491234295026124522521014913167053616074932498779995143527443436772196345370978873562116861517028099395617318653305165265012087623052701260016201890403840272851164059181432520749074834295283637328030673080375070338239204228943221237615777902664865776069505488045658314826451676337819778672037348534457621813518290023265862221651364084224508377848069207304606570260013791036135338731979513633579161101031855034626735907520452827235339405436792533455693505664327069824003521029715108707061940605353462056705189990139696523434379121511121436298703422081986842599987605025395501071481929144874351578070327939752230209890790479619260995930096730066883491969690501150111472493953365642948094215629436011561208629491306503133401718603232653457093355293296544634074605820483173387133728288079542511132244071638679633080307801188893047184429378006885869732069127400243288078157132002623149527164713521820842414523889301711135909639772083340928237757935611764241454326699777614738890946593220306064957663705689391719975506603095104980852264817838724871172171242236054038528633001063009959624832824289021265418993191303464433283759759961317217728777724177111000215667253975430973740509374508068408919926058902029370522825464171963883364392279092601548835680268222024992313661648239179945455762233269624380330742927040194561011043643878341296624540189427461239597983941248228792802489990257945303127713838859645964245525183414498308528021726990454973599247272763286556886897056203781015974855440125958762969240216272354975765346883609471314934847988331498906263267003408389319268254063242552529825228148849837514491314970761828207858554201536941041288755099527966433988206636019304296956313371294377930499311353351213106892839868641524676560890431832618800080287130654321965590459315905627658685462931150535174153180794526905993900081356188591816718612101064180403599369699543352958988183256303950795426588640586036348037508672319684731232438821629609445637268048911952202995055461937638764954954516105077229770859186090228410356201709039485706334800401208966357195924981775077680022921270823606089665226154132951233972248135013564357735760666686221470336665789938509267512580441751291330920528690107527191051315403382912708422800457470924040566569205205765099465559884582245246172739848594583171536882)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8589247504806682855256205865,8747283257500203060253719285839582278399634668927907884315615393769559598185674250498812754412674290121241631666580010,69691375925493147428529279969836,38313243082525698025324901408893797280098861,38313243082525698008399644209923057177963054,2562386379444690082233847684994929257137887081981651429181869857167464284489172730131884689733880420018702538801435224623,2592645887387374839719173521853009802081785903736137250548720498432913590396395694247960709853307341659276589135789402672,312791306084509853875237264402589948249752981233200659359992356275242458282936365765200141295796466997543628412398129,4605853698745472982068613702693244988284403505173698935937174101450386131901321985049981344089096075272628801,570911791224741243513593725497485891,309094812348864558830757435447251400258933881279867016059736551943100741399521421794164093390110610185595214444472902,1785870989814090243561679597899646721174087,5578374773054000915233326127867409762076178881309677460525609279288915199566861388459175478054366297351844303571137964619,66674807898900740310050872799495310376629493690356371538448984043003575737048861283647527221331854469100440122529220242167,32453598578868994207128212440460218,1020286657173300662498371487968262772784218592970177682242167283826755742190321454895747088356639652774821450853307,37731447119466179081221937849281855029234519217886993910618834498408563545377928552174215385482877528791878577101,1366739494156714568176658648954740709043157,68942213587457369642027597117020980119500658624822086483300605731260852432437913608023887176896450136198736723280394300374,2262668397733772302877773755848211318886548775720559556830350387815479650684239485350861270565005795729433076475527246273597394758649,7593379702701998313570183955961240539651211291859898976336093117636482975318829405692452116704543709248125113817369670045762119431501199309492016894902225972223]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 346051082233067403300481152097399408191976302739111396375191033660383160358077014228912441373225255378823972610669176567546569603827728394144764736180983845191440190549014179082072384090066218930500167971580186175115027893942483830994622773551842388241664455701163831280199400166185067934578236079992189486524607613377390020555961526469072658833106961811483097575767685551221254626761558015866464050011733063593333150831920643225034171648697345365344167336869727973498424194896747941800663486671173348660998814854480754512371423680147854019995752015829120323060983792850311378458189273781075707591205737894580086325236497171567240710012349535029600322953579415525534381385838059044731465731608302169208330113086552234567487737593008540959637553670082495159000905692341860205476861484678284092842149224136032535913587190212009704617364316925423487922722198829773187328772771601073118896106297467289794983418715202813080318851949359625036558408805628175761474901148256116662695173187906707242232134251487085248435297251796882695646835308716574895566528518175501572607196356076732370495473814090417241409980510331112846976325627836991120834484655223433556035678370497048115718041022130705075618631749222274273762677138400224909071135177950415512560081001864726086211068256095212820997143426933015445139812418902925534058991425239471372953328853810321339448054506938610573227540509012885217874747855871821368597849754949722357578188213761563795563946087908732508790799179064279237333142029680172414806695740189789456182447347024729141738788822693829714030965272719499078097108018193915669150741968173409175211565220117789625067416053465815340218761986183659469648892034578162596734302994188693419228217735045204999687817581059517153751751217802257887940630852446236400689034011007999903458563156029591872955016999241973355657874258807664145284737146867352231365244152564251390679674608598600734357958856398365347960088380401596618217654581956810783454548999135090717482815544450658785677583273881079688659134444796216698849094676128467102417725747736798318614291694825673704886868282100875573716765808681241389247791741444662340225052607584917575629517964674747262933365152980606142543910435700703244732729789821990839605262167450342341792540322110423635809996223137673836363136290705435130556384573918615001639283564589646728977038339536501079201022329784172221005385958937240513961923789055251882946463410340218863307882169744891597820805547544318924965998114649211601113009837689889815443754672429024574734632836646987519978732331409645367521591652285447385281755864337294992129374401670977107933664866098671295566036895215690786444877981811653990244044766197268948974088986008304228429382712133440604336699930464139171872392058805461550148613382577308079430513550390011609181887628531094349110211230387228639426781829090907056801078514829876)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4437086614293658086717048532095,81921771140850048461767148845775350301132238777133881908281205658407996398043139187215009686047839382628911393936,1037271317149845271286470750340741328028249901410467738119124073310639906305759518943189843157589742275663289756823,8581055893350610675344464207468590974355301115936274710750609717697041201155332557593259026013930864931454157934668965,45284876073451485238292872681126569934377898051384380681511436716530907710431251995221053441971647839558818484947731433499897,1037271317134167058091226120866839232064270791463616219638481526566339982599012975844928716539923599822762039946492,8139014636096234735201058294175796268368236635935200775225528834868477628454437585938537980567241382918288033884253437,1013490819000004036242023009968661048946133061506084432991549972923997477720488064345968371992867158807360282144002,8139963673200166564800892246918097229701560845601000530075222932706746231076968061802816090256920823873860499476163844,682184963428579544277249955223618084309615373601308969767151536863245141595524629861132283356492911164490119597108485,46359081906264985874166872253955733127770781516329528818589763161897330553159952636421232296460675320937390829163672198294792,1013791469146576942736337049258184408919028201617384524627498485969775030666468751642488654584957258963359354694921,70981927391724830472157986084209970571150213749799756304993865388640968976711175344328544848109714730274045597934774496522,81921771140850048461767149840421823120705523087898378201922885859320297992738574068142963472366833407695662460171,70981927391724573595827763811569734532887157124934959029495965779589876834265873324549236724383975267088286020028371938572,8248601465829956883517946192744743152032317359103929573397480418382673115147914753292542867933157080643496625408421133,70981927391724830472152244183934643365942315519809216801018043621545034514015862861838942377042800999927989340648480288014,8139014636096234735201058294175796268368236635935200775218900092824292672043622030326926840464619645346696278621400336,84326678745610453687125976976887631417164937707216001455885471613256978439760498233321837460393842534533612809489,84326678745610453687125977971534104236738222017980497749527151814169280034455933114249791246712836559600363875602,570245937188548575606680865869979723546095087341654903472666693615493612126401384188141673255597489830025320508225644520385811,8304952660038204760337287820706571664798465392792882314532783782557867275941583588123376982263714818131640361901206804,8304952660038204760337287820708063755968964679094544812786244679791436466160058746146024429023821617563234429135072534,1006909358621820908632561791106536029300819990124991403002622103423844476765803795935110958153775061807004244880663,69610099754611784423046008458060393346408356133210644057288888436171282035861845525707735553870786868482400864181092986143,2967419107278430314271948121839390065536288,546263261198619040310169739422539052477361187405176302303656143334557839114609394968325675218331588174324568085899870336036137,11630811632073533307140643879317271889169040367841170406180789093073399546922152955162659514442257798603132221158911238879871960134823393,776178617605716201926851812251493539847038161426157742241194647945769902889879540868629071937392601793565110920362596568056567567989613335144645799850264314211577316,570245937172537000763753543611386231460420860732251304636335342656937891846655852661792001149212682319108529713472050779237871,8664553383749368037824089503642012446385121561316603513352785062888503392475115876006856529902497998655985790652362224,2592645885283043942538316053039384351121915011316856493081465775017612819043061867378830972090706449327546662627676630514,121244073073699475530539316746138591952702688459020803642305036254026402748121291520472724610266264027896327667,122858696099356485874713334656431261159023470211395273553416298796954796452887584825354017671655792511230782964,980154761518866869027754354912893473589590578488032227447108975649113010343284502896336696187853938654312390569467,1017095758472606158564544991138464031616372628728579050608089704962456558192506953475171291714794079242492332584447]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 37490531115123304053404583468583187633998701895075276119136963567869284514723477124210588858677005848500791054311486747081651488023967136599269557760323510696842110638658576464321922781963803632085917229415214413337607292054607295448189811274614178383450686618273017328425190634571884024841205835462056898807070652442835590604720854841986165805142907631386370986021150765458545584661787363413038806710519804696251430693890249600300197305780020693625123510514364345878501049291491003706190585904266835505149068003416776846078107937769770874763014835646540632272061554090639057695839890514181515971171169565909063778853020003465138069156190149030995690698518807379913001797016326130076289862642565233719461055400643326533543228093173679735568640032744406768502019537070634463838468287691807905106168169225094944646061343189251791998518249486354631597552399305681942949267433388042749946639437428728592643604401531674017359002974186809760712890338039401055087888642903202290881308851898463564992903625400837925718261352120769044940720320427631077560447595204419789172887063709495563039469126557248465048571491999134180502396280344868811927898419424730681384386229559195073500705705888774582918604143330941035548011570411049250508258209647527091410472110507459454951224301591132378858559029736636762337613964838818297470246109378920212274589280716995175216804418066864302558647181988184013019952026902736684187840002953335947613554851982939687979734132480490116828857432251320531588135421294679287430358517961295154764207601956099423491120004673239893861261256271395302339478311116680439302244005172861023784084561898037758270087400042631577574805762095436739945084616974067046222990719400982267106284070379930212147251534365257469544263296634329255629007238702520618123547591121543141625809796672243608872074180662998312301856695184953619498791397862861427832358262885539245556393649787754432700111712189470160586090425193440736331953945643884015114735367201654087516964280412482044190997794073789438912277034906682282619650642964597271898420040278920971755516545545335799730716002299572337720993635059877769865471833340343643354023945593439380395215207508712573064579428181028638523915519944794408469225395818450839373579625945910067128543280865942447655740196247751358337814655630442623008407035558655290879135809698126715758746960044304516983026738317862220650990444511898922075432952800496730488101844293242969790406094479450161291112425356159445162629074854378432800066081632843342465887027063594917856364128055503209927911399356981283010678322730573532267081488384858188190887741303320745571898029231245714072759589321164558355352011760991162642261829414142485549874182203666846368189950675545387855562021839103584925104376834533132824397881983577642755410182106440418497484219755626665926543733634975823704156220933591898961102381421351840203836169257267273333197059513651012102048372146868626373560353712495649014906926858187293025122553647581342432536862386986749293669291847028990027118847385690365939627736712342476016973233375199481670549405564593031868107919592593)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [562238000335140744880936889067914433076871628790317041139848676111826579630626659263818652579733872684745]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 202 s15 11776 (Replay.Compact.unpack 202 11776 1534255673934575994974539358507724080912831451169055754311837394727293314324753176694687567107170169914757697074818884621467195053389037864081842673281784281668750327266579686401161997247891035855307696639543681936517689441367356666536311039591214838729684390181031483383881077843761498574208422060530275024345567801598123716898854854326722692179120142009552075282210035138289071298704528059582105865375756666044319190048140427993986567505299122521749166560712464920371351645733295960444883392574004807551078301546173635631215657156171767739076631573318457541297924608940503618701725150253834479662342790754987909107954132493885124628401842821730988956952770734847651475729004479175097289057400342470732674291102058059046506603266746660962029597398366941458898570416321546706207136383892242097978855373561008082975009759173144559981927438564345911712300667849436486924081270894677279473948512755914559469745794329925689456487596848288565512300466313337156191380725654647832043116134026860852890938515010552302337641489957839939811595008936157679921155463334513903855604775482621557663282300745253418326698843224996745515027624938091054075859208980)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496746462261212657835135510951991541958597202711413352 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 11977
  rw [show get s16 11977 = 3618503004345730155203496746462261212657835135510951991541958597202711413352 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496746462261212657835135510951991541958597202711413352)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = false)
    (b16 : f 16 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b24 : f 24 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496746462261212657835135510951991541958597202711413352 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496746462261212657835135510951991541958597202711413352 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=33 ∨ z.val=45 ∨ z.val=47 ∨ z.val=49 ∨ z.val=53 ∨ z.val=58 ∨ z.val=96 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b16,b22,b23,b24,b26,b29,b48,b49,b51,b61,b65,b67,b76,b77,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b16 : plus l z d 16 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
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
    exact eq.mpr (j9.mpr trivial)
  have b24 : plus l z d 24 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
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
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b16 b22 b23 b24 b26 b29 b48 b49 b51 b61 b65 b67 b76 b77 b86 b90 b102 b113 b125
