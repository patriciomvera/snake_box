import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4211067) (leaf 49393565744))) (.fork (leaf 46734412128261) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 101716973625397) (.fork (leaf 4243765) (leaf 138003676356763))) (.fork (.fork (leaf 51157071) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 23 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 57842559)) (.fork (leaf 72022508068867) (leaf 130303738880045)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (.fork (leaf 53418339) (leaf 68727329300533)) (.fork (leaf 4309325) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470490374939) (.fork (leaf 97318524526761) (leaf 136903762043033))) (.fork (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))) (.fork (.fork (leaf 86322065858587) (.fork (leaf 462973264647) (leaf 9328181252))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 54516201)) (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795))))) :=
  ⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),⟨(incC true 21 42 6 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 68727732019293))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 41206341687)))) (.fork (.fork (leaf 4538759) (.fork (leaf 434381398715) (leaf 4292977))) (.fork (.fork (leaf 57236277) (leaf 87421576536091)) (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 4391265))) (.fork (leaf 113811198713999) (.fork (leaf 49289067) (leaf 124806583574659)))) (.fork (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 43433863667727))) (.fork (.fork (leaf 4407735) (leaf 53332555800657)) (.fork (leaf 43219853397) (leaf 440421933773))))) :=
  ⟨⟨⟨(monoC true 20 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),⟨(monoC false 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472101184289) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 47514288148)))) (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 95119231787051) (leaf 123709085524113)) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555))))) :=
  ⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (missingC h 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391291) (.fork (leaf 688339999733990169691568619526) (leaf 124807926014083))) (.fork (.fork (leaf 50198970428) (leaf 452503003883)) (.fork (leaf 4309257) (leaf 601)))) (.fork (.fork (leaf 52828443) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))) (.fork (.fork (leaf 85218258280467) (leaf 67627146567755)) (.fork (leaf 119307817394325) (leaf 460020114175))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 1 1 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985)) (.fork (leaf 89618989211651) (leaf 113812943986823)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 455724622579) (leaf 25840603766799))) (.fork (.fork (leaf 42817151055) (leaf 35737953542185)) (.fork (leaf 53598585) (leaf 4506097))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470893077275) (.fork (leaf 67626072629275) (leaf 4424193))) (.fork (leaf 99509627953203) (.fork (leaf 136903762026649) (leaf 107213323526147)))) (.fork (.fork (leaf 4243787) (.fork (leaf 4227393) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 4260137)) (.fork (leaf 51809779796) (leaf 55450203))))) :=
  ⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42145980485) (.fork (leaf 767577832769376733023948816406) (leaf 1178595087991454503742496931932))) (.fork (.fork (leaf 110511187370119) (leaf 435992208065)) (.fork (leaf 822053845287203943693542834244) (leaf 57285435)))) (.fork (.fork (leaf 4407727) (.fork (leaf 119311441764505) (leaf 4309357))) (.fork (.fork (leaf 16079800114231795843) (leaf 4456857)) (.fork (leaf 56367819) (leaf 124801751244899))))) :=
  ⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 476933612333))) (.fork (.fork (leaf 140204578889951) (leaf 50976825)) (.fork (leaf 15976165094388424707) (leaf 128108608430249)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 4407775) (leaf 53926305))) (.fork (.fork (leaf 400822870753) (leaf 139104664330421)) (.fork (leaf 4440523) (leaf 48453926946))))) :=
  ⟨⟨⟨(monoC true 9 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC false 22 9 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 47832447049751) (leaf 4391269)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 40132468775) (leaf 138003407790235))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031))) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 44964896879) (leaf 49108821)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 96210421899303) (leaf 66527500754985))) (.fork (.fork (leaf 135805190037703) (leaf 55614063)) (.fork (leaf 31339772813353) (leaf 53565813))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC false 12 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 397735486167) (.fork (leaf 4424177) (leaf 57465681))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 1267728283084220674326203465856) (leaf 123709622493337)))) (.fork (.fork (leaf 107211712913411) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 120407060602907)) (.fork (leaf 56548065) (leaf 7194383321030331514884))))) :=
  ⟨⟨⟨(incC false 9 18 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 123709085573265) (leaf 4276601)) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 134704738771141) (.fork (leaf 4243837) (leaf 51407077454))) (.fork (.fork (leaf 42334217707533) (leaf 53205321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 113811198697607) (.fork (leaf 444985893593) (leaf 4489679))) (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 4391295) (leaf 457201197817)))) (.fork (.fork (leaf 647) (.fork (leaf 55528894341157) (leaf 69826975162455))) (.fork (.fork (leaf 106113677861009) (leaf 57662313)) (.fork (leaf 4530727) (leaf 1134023806189555049689116655690))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 47421063) (.fork (leaf 464852542219) (leaf 48051224604))) (.fork (leaf 54430859288579) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323)))) (.fork (.fork (leaf 408608449269) (.fork (leaf 1049843277800734667185862017064) (leaf 140204578660475))) (.fork (.fork (leaf 95115071037453) (leaf 50601672770)) (.fork (leaf 134706081079523) (leaf 99516339658901))))) :=
  ⟨⟨⟨(monoC false 3 1 (by decide)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC false 16 33 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 53008689))) (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 131403384741935) (leaf 35737416622125)))) (.fork (.fork (leaf 4407767) (.fork (leaf 15940171481205268579) (leaf 119309428072601))) (.fork (.fork (leaf 56187573) (leaf 138001260109979)) (.fork (leaf 45636067449) (leaf 443643552467))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 4235779))) (.fork (.fork (leaf 96214716899371) (leaf 4211071)) (.fork (leaf 127007083520135) (leaf 53823291506)))) (.fork (.fork (leaf 641) (.fork (leaf 69827109511271) (leaf 48731943))) (.fork (.fork (leaf 4588017) (leaf 88521223381137)) (.fork (leaf 57613155) (leaf 22541129293829))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(monoC false 10 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132503030833297) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 4325697) (leaf 129207986053219)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 4309329) (leaf 72020360519683))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138)) (.fork (leaf 631) (leaf 110511187435657))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 437334549187) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (leaf 76425118900227) (.fork (leaf 16516663028424859803) (leaf 4260169)))) (.fork (.fork (leaf 124801482776611) (.fork (leaf 405386830573) (leaf 100617059360903))) (.fork (.fork (leaf 58399683) (leaf 11545476112387)) (.fork (leaf 96218744217647) (leaf 53332287348809))))) :=
  ⟨⟨⟨(incC true 4 8 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(incC false 14 29 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16079734143533146123) (.fork (leaf 458543538941) (leaf 655))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 583)))) (.fork (.fork (leaf 101716972740661) (.fork (leaf 4210975) (leaf 88521223397517))) (.fork (.fork (leaf 56908557) (leaf 48856629288)) (.fork (leaf 133605897822307) (leaf 55073325))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),⟨(incC true 18 37 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 8 (by decide)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 50059209)))) (.fork (.fork (leaf 4506001) (.fork (leaf 101716973494325) (leaf 4276533))) (.fork (.fork (leaf 138003407855771) (leaf 6425)) (.fork (leaf 47797941) (leaf 1223161534459014884902752075886))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(monoC false 17 8 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(limitC h false)⟩,⟨(monoC false 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 85214231748619) (leaf 16079778123998781467))) (.fork (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)) (.fork (leaf 665) (leaf 35738356211759)))) (.fork (.fork (leaf 473846227747) (.fork (leaf 72022508199939) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424149) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 455456154355))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 635) (.fork (leaf 35737953558581) (leaf 437603017411))) (.fork (leaf 68727329169461) (.fork (leaf 57449295) (leaf 80823433846787)))) (.fork (.fork (leaf 86322065793051) (.fork (leaf 56531679) (leaf 4309265))) (.fork (.fork (leaf 80814775779332) (leaf 792339658304644129070137081888)) (.fork (leaf 54532587) (leaf 114912858284177))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 134705007239381))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4210967)) (.fork (leaf 1119166712108040132263515553860) (leaf 51138609226)))) (.fork (.fork (leaf 55401045) (.fork (leaf 24740152582149) (leaf 4522421))) (.fork (.fork (leaf 615) (leaf 767577834835439090877182820374)) (.fork (leaf 4571527) (leaf 434515632827))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (missingC h 36 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(incC true 2 4 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309361) (.fork (leaf 822053845287203943693542785036) (leaf 122606352326811))) (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 139100905971885) (leaf 124801482793059)))) (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 53331750395977))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 50796579) (leaf 54494462076))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩,⟨(monoC false 21 9 (by decide)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 1183547452611514839355532492894))) (.fork (.fork (leaf 53778831) (leaf 29140078370853)) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)))) (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 569))) (.fork (.fork (leaf 426730054437) (leaf 4587977)) (.fork (leaf 47235773) (leaf 132507192058031))))) :=
  ⟨⟨⟨(incC true 17 35 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC false 28 57 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC false 2 5 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464718308107) (.fork (leaf 114909770817677) (leaf 54876693))) (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 50333204542) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 53332690001951))))) :=
  ⟨⟨⟨(incC true 22 44 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 37 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 30 (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 52822711) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 47978187) (leaf 57088803)) (.fork (leaf 105015105675311) (leaf 67627146567723)))) (.fork (.fork (leaf 16408510665058967587) (.fork (leaf 56171187) (leaf 138001394393243))) (.fork (.fork (leaf 45501833335) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 6 2 (by decide)),(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107211175518211) (.fork (leaf 4440573) (leaf 4587989))) (.fork (.fork (leaf 53554823278) (leaf 639)) (.fork (leaf 4530727) (leaf 53332555767885)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 45631544647683))) (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 4276521) (leaf 130304007577645))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 54 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 51944013910) (leaf 629))) (.fork (.fork (leaf 4210999) (leaf 110512261111943)) (.fork (leaf 436126442177) (leaf 67627683438675)))) (.fork (.fork (leaf 396124676821) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 124802288115811) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 58383297))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC false 8 17 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105015105904687) (.fork (leaf 85214231765019) (leaf 15971660945005240323))) (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 653)))) (.fork (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 653673446877058986333161201670) (leaf 4596271)) (.fork (leaf 4489675) (leaf 56892171))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),⟨(monoC true 18 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48588161060) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (.fork (leaf 4555235) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 599))))) :=
  ⟨⟨⟨(carry (missingC h 17 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 911196409186092209084383756336) (leaf 53332287332425))) (.fork (.fork (leaf 85218258313243) (leaf 67627280851043)) (.fork (leaf 119309428007063) (leaf 56138415)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 671) (leaf 54122937))) (.fork (.fork (leaf 53331750412365) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 139105067180253))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455590388467) (.fork (leaf 1084509830362490931463398277174) (leaf 53332690051153))) (.fork (.fork (leaf 53582199) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 89620063739907)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 44535523156043))) (.fork (.fork (leaf 125909315919971) (leaf 46440415236)) (.fork (leaf 792339655980340863884071403552) (leaf 54680061))))) :=
  ⟨⟨⟨(incC true 16 32 6 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 4301323) (leaf 4309293))) (.fork (leaf 4268551) (.fork (leaf 55433817) (leaf 41877512257)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 35737416605713) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 124801348558915))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54335955) (.fork (leaf 62128917192781) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 15976151900248694787)) (.fork (leaf 55827081) (leaf 4555191)))) (.fork (.fork (leaf 43488321625) (.fork (leaf 440690401997) (leaf 136905641074869))) (.fork (.fork (leaf 123705863905425) (leaf 4522419)) (.fork (leaf 38655893521) (leaf 4538755))))) :=
  ⟨⟨⟨(monoC true 9 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 132507191861423) (leaf 54431396159491))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 55024167)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 50735906884) (.fork (leaf 130307497681093) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 69825498701855)) (.fork (leaf 53002939) (leaf 467805692693))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 33 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 1 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526963769417) (.fork (leaf 26941189365777) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 138001260044443) (leaf 4342113)))) (.fork (.fork (leaf 681) (.fork (leaf 123709890961617) (leaf 66528440295513))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4235779) (leaf 53957525620))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (leaf 53746059) (.fork (leaf 138005152948451) (leaf 40133315338245)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 4555265) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 4473289)) (.fork (leaf 102814740209691) (leaf 56711925))))) :=
  ⟨⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 47245819920) (.fork (leaf 4358465) (leaf 133606032564323))) (.fork (.fork (leaf 114909770817679) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 72022508003331)))) (.fork (.fork (leaf 65426781003799) (.fork (leaf 4440517) (leaf 100615582834823))) (.fork (.fork (leaf 42414448713) (leaf 53401953)) (.fork (leaf 66528306044981) (leaf 4243789))))) :=
  ⟨⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331))) (.fork (.fork (leaf 16512158879041675419) (leaf 138004481728683)) (.fork (leaf 4571545) (leaf 56498907)))) (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429))) (.fork (.fork (leaf 62128917192721) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 55990941))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (.fork (leaf 57826173) (leaf 134702322573365)) (.fork (leaf 134702322065461) (leaf 91818415939715)))) (.fork (.fork (leaf 390084141765) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 64328208916533))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC false 4 9 2 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (leaf 4276531) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 817101480593356630685620125706) (leaf 102814874558491))) (.fork (.fork (leaf 463107498759) (leaf 4342033)) (.fork (leaf 734096635537178628) (leaf 4260217))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 831958574674831012416107118608) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 51272843340)) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 84122371432583) (leaf 53188935))) (.fork (.fork (leaf 4334095) (leaf 822053845287203942044074016780)) (.fork (leaf 57252663) (leaf 141304224751857))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587991) (.fork (leaf 51517563) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)) (.fork (leaf 56335047) (leaf 124801751228515)))) (.fork (.fork (leaf 54319569) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 54628696190) (leaf 132506789404873)) (.fork (leaf 55810695) (leaf 43354087511))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel)),⟨(monoC false 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1183547452611514839356069363806) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 99513654517813)))) (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 54893079))) (.fork (.fork (leaf 132506252353681) (leaf 137997233119339)) (.fork (leaf 4211027) (leaf 4243797))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel)),⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 128108474425541))) (.fork (leaf 452637237995) (.fork (leaf 4407687) (leaf 432904823479)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (.fork (leaf 51337317) (leaf 85218258280459)) (.fork (leaf 62129722662957) (leaf 16404006515675783203))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679))) (.fork (.fork (leaf 96216999387271) (leaf 54155709)) (.fork (leaf 1143923699357457876775989264462) (leaf 475188568873)))) (.fork (.fork (leaf 4465183) (.fork (leaf 96210421899279) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 118210990497927) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 43433863553039))))) :=
  ⟨⟨⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 66524816023605))) (.fork (.fork (leaf 4555249) (leaf 68725987057749)) (.fork (leaf 123709622395033) (leaf 4407683)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 4489709) (leaf 102814740275227))) (.fork (.fork (leaf 56695539) (leaf 46977351692)) (.fork (leaf 4292929) (leaf 127008962797667))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 4309289) (leaf 137997233135739))) (.fork (.fork (leaf 72019286777859) (leaf 95118829920301)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)))) (.fork (.fork (leaf 50436087) (.fork (leaf 42280214599) (leaf 4440541))) (.fork (.fork (leaf 92919001391241) (leaf 53385567)) (.fork (leaf 67627683438643) (leaf 53332555735117))))) :=
  ⟨⟨⟨(monoC true 11 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC false 19 9 (by decide)),⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51697809) (.fork (leaf 4391277) (leaf 138004750229731))) (.fork (leaf 4522393) (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 16084238292916330507))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 43891023967))))) :=
  ⟨⟨⟨(monoC false 26 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 52451565)) (.fork (leaf 708149458509379421723259224078) (leaf 140203773255855)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 48722395174) (leaf 133605898084451))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 1049828770395719859609753681960) (leaf 139105067032699))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),⟨(carry (missingC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 55237185)) (.fork (leaf 134702859460661) (leaf 40266702889)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 52642485) (leaf 4440477))) (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 1163730740281207899548793618518) (leaf 56154801))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),⟨(incC true 0 1 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 443375084243))) (.fork (.fork (leaf 57990033) (leaf 76424849481731)) (.fork (leaf 1257824460501553204927940493436) (leaf 50616333)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 4489713))) (.fork (.fork (leaf 97318390276241) (leaf 119311307448473)) (.fork (leaf 107212249784323) (leaf 425119245087))))) :=
  ⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩⟩⟩,⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 61029808201775) (.fork (leaf 4211019) (leaf 1218209169838954549289179250796))) (.fork (leaf 14844950634499) (.fork (leaf 127008827564131) (leaf 46574649350)))) (.fork (.fork (leaf 4227369) (.fork (leaf 406997639919) (leaf 58384671))) (.fork (.fork (leaf 4440571) (leaf 42334217674757)) (.fork (leaf 625) (leaf 767577834835439091427274276902))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),⟨(incC false 15 30 7 (by decide +kernel)),(endC h 14 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 53221707) (leaf 67627817787491))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 62126769446957)) (.fork (leaf 16084304263614980227) (leaf 461630923525)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 445120127705) (leaf 53331750395921))) (.fork (.fork (leaf 58219437) (leaf 53332287348821)) (.fork (leaf 140204578889967) (leaf 15971647750865510403))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),⟨(monoC true 3 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 649) (.fork (leaf 30239724216359) (leaf 861672762837914890463374573596))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 52271319) (leaf 4407755)))) (.fork (.fork (leaf 56875785) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(monoC false 29 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 68727732084829) (leaf 411695833851))) (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 134705544192197) (leaf 23641312026627)))) (.fork (.fork (leaf 4440501) (.fork (leaf 53025075) (leaf 48158433))) (.fork (.fork (leaf 132507192107217) (leaf 86322064891931)) (.fork (leaf 1010224360840251973481320742936) (leaf 4366867))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel)),(incC false 18 36 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 2 2 (by decide)),(monoC false 7 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443777786579) (.fork (leaf 140204310323383) (leaf 124806046703747))) (.fork (leaf 58039191) (.fork (leaf 4268551) (leaf 643)))) (.fork (.fork (leaf 53762445) (.fork (leaf 57629541) (leaf 4588033))) (.fork (.fork (leaf 4506057) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 47380054034))))) :=
  ⟨⟨⟨(incC true 8 16 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 29 11 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 3 (by decide)),⟨(monoC true 27 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 58384705) (leaf 72020360585219)))) (.fork (.fork (leaf 4473285) (.fork (leaf 118207768879239) (leaf 633))) (.fork (.fork (leaf 437468783299) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 99517815234611))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (leaf 4260113) (.fork (leaf 1105924) (leaf 54499815))) (.fork (.fork (leaf 127005338427527) (leaf 7129)) (.fork (leaf 101715631349911) (leaf 458677773053))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 4243805)) (.fork (leaf 138003542139035) (leaf 52631811)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4276581) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4211067) (leaf 49393565744))) (.fork (leaf 46734412128261) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 101716973625397) (.fork (leaf 4243765) (leaf 138003676356763))) (.fork (.fork (leaf 51157071) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 57842559)) (.fork (leaf 72022508068867) (leaf 130303738880045)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (.fork (leaf 53418339) (leaf 68727329300533)) (.fork (leaf 4309325) (leaf 1228109365533442170262822191216)))))) (.fork (.fork (.fork (.fork (leaf 470490374939) (.fork (leaf 97318524526761) (leaf 136903762043033))) (.fork (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))) (.fork (.fork (leaf 86322065858587) (.fork (leaf 462973264647) (leaf 9328181252))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 54516201)) (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795))))) (.fork (.fork (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 68727732019293))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 41206341687)))) (.fork (.fork (leaf 4538759) (.fork (leaf 434381398715) (leaf 4292977))) (.fork (.fork (leaf 57236277) (leaf 87421576536091)) (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 4391265))) (.fork (leaf 113811198713999) (.fork (leaf 49289067) (leaf 124806583574659)))) (.fork (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 43433863667727))) (.fork (.fork (leaf 4407735) (leaf 53332555800657)) (.fork (leaf 43219853397) (leaf 440421933773))))) (.fork (.fork (.fork (leaf 472101184289) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 47514288148)))) (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 95119231787051) (leaf 123709085524113)) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)))))) (.fork (.fork (.fork (.fork (leaf 4391291) (.fork (leaf 688339999733990169691568619526) (leaf 124807926014083))) (.fork (.fork (leaf 50198970428) (leaf 452503003883)) (.fork (leaf 4309257) (leaf 601)))) (.fork (.fork (leaf 52828443) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))) (.fork (.fork (leaf 85218258280467) (leaf 67627146567755)) (.fork (leaf 119307817394325) (leaf 460020114175))))) (.fork (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985)) (.fork (leaf 89618989211651) (leaf 113812943986823)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 455724622579) (leaf 25840603766799))) (.fork (.fork (leaf 42817151055) (leaf 35737953542185)) (.fork (leaf 53598585) (leaf 4506097)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470893077275) (.fork (leaf 67626072629275) (leaf 4424193))) (.fork (leaf 99509627953203) (.fork (leaf 136903762026649) (leaf 107213323526147)))) (.fork (.fork (leaf 4243787) (.fork (leaf 4227393) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 4260137)) (.fork (leaf 51809779796) (leaf 55450203))))) (.fork (.fork (.fork (leaf 42145980485) (.fork (leaf 767577832769376733023948816406) (leaf 1178595087991454503742496931932))) (.fork (.fork (leaf 110511187370119) (leaf 435992208065)) (.fork (leaf 822053845287203943693542834244) (leaf 57285435)))) (.fork (.fork (leaf 4407727) (.fork (leaf 119311441764505) (leaf 4309357))) (.fork (.fork (leaf 16079800114231795843) (leaf 4456857)) (.fork (leaf 56367819) (leaf 124801751244899)))))) (.fork (.fork (.fork (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 476933612333))) (.fork (.fork (leaf 140204578889951) (leaf 50976825)) (.fork (leaf 15976165094388424707) (leaf 128108608430249)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 4407775) (leaf 53926305))) (.fork (.fork (leaf 400822870753) (leaf 139104664330421)) (.fork (leaf 4440523) (leaf 48453926946))))) (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 47832447049751) (leaf 4391269)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 40132468775) (leaf 138003407790235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031))) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 44964896879) (leaf 49108821)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 96210421899303) (leaf 66527500754985))) (.fork (.fork (leaf 135805190037703) (leaf 55614063)) (.fork (leaf 31339772813353) (leaf 53565813))))) (.fork (.fork (.fork (leaf 397735486167) (.fork (leaf 4424177) (leaf 57465681))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 1267728283084220674326203465856) (leaf 123709622493337)))) (.fork (.fork (leaf 107211712913411) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 120407060602907)) (.fork (leaf 56548065) (leaf 7194383321030331514884)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 123709085573265) (leaf 4276601)) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 134704738771141) (.fork (leaf 4243837) (leaf 51407077454))) (.fork (.fork (leaf 42334217707533) (leaf 53205321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) (.fork (.fork (.fork (leaf 113811198697607) (.fork (leaf 444985893593) (leaf 4489679))) (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 4391295) (leaf 457201197817)))) (.fork (.fork (leaf 647) (.fork (leaf 55528894341157) (leaf 69826975162455))) (.fork (.fork (leaf 106113677861009) (leaf 57662313)) (.fork (leaf 4530727) (leaf 1134023806189555049689116655690))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47421063) (.fork (leaf 464852542219) (leaf 48051224604))) (.fork (leaf 54430859288579) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323)))) (.fork (.fork (leaf 408608449269) (.fork (leaf 1049843277800734667185862017064) (leaf 140204578660475))) (.fork (.fork (leaf 95115071037453) (leaf 50601672770)) (.fork (leaf 134706081079523) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 53008689))) (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 131403384741935) (leaf 35737416622125)))) (.fork (.fork (leaf 4407767) (.fork (leaf 15940171481205268579) (leaf 119309428072601))) (.fork (.fork (leaf 56187573) (leaf 138001260109979)) (.fork (leaf 45636067449) (leaf 443643552467)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 4235779))) (.fork (.fork (leaf 96214716899371) (leaf 4211071)) (.fork (leaf 127007083520135) (leaf 53823291506)))) (.fork (.fork (leaf 641) (.fork (leaf 69827109511271) (leaf 48731943))) (.fork (.fork (leaf 4588017) (leaf 88521223381137)) (.fork (leaf 57613155) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 132503030833297) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 4325697) (leaf 129207986053219)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 4309329) (leaf 72020360519683))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138)) (.fork (leaf 631) (leaf 110511187435657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 437334549187) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (leaf 76425118900227) (.fork (leaf 16516663028424859803) (leaf 4260169)))) (.fork (.fork (leaf 124801482776611) (.fork (leaf 405386830573) (leaf 100617059360903))) (.fork (.fork (leaf 58399683) (leaf 11545476112387)) (.fork (leaf 96218744217647) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 16079734143533146123) (.fork (leaf 458543538941) (leaf 655))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 583)))) (.fork (.fork (leaf 101716972740661) (.fork (leaf 4210975) (leaf 88521223397517))) (.fork (.fork (leaf 56908557) (leaf 48856629288)) (.fork (leaf 133605897822307) (leaf 55073325)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 50059209)))) (.fork (.fork (leaf 4506001) (.fork (leaf 101716973494325) (leaf 4276533))) (.fork (.fork (leaf 138003407855771) (leaf 6425)) (.fork (leaf 47797941) (leaf 1223161534459014884902752075886))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 85214231748619) (leaf 16079778123998781467))) (.fork (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)) (.fork (leaf 665) (leaf 35738356211759)))) (.fork (.fork (leaf 473846227747) (.fork (leaf 72022508199939) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424149) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 455456154355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 635) (.fork (leaf 35737953558581) (leaf 437603017411))) (.fork (leaf 68727329169461) (.fork (leaf 57449295) (leaf 80823433846787)))) (.fork (.fork (leaf 86322065793051) (.fork (leaf 56531679) (leaf 4309265))) (.fork (.fork (leaf 80814775779332) (leaf 792339658304644129070137081888)) (.fork (leaf 54532587) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 134705007239381))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4210967)) (.fork (leaf 1119166712108040132263515553860) (leaf 51138609226)))) (.fork (.fork (leaf 55401045) (.fork (leaf 24740152582149) (leaf 4522421))) (.fork (.fork (leaf 615) (leaf 767577834835439090877182820374)) (.fork (leaf 4571527) (leaf 434515632827)))))) (.fork (.fork (.fork (.fork (leaf 4309361) (.fork (leaf 822053845287203943693542785036) (leaf 122606352326811))) (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 139100905971885) (leaf 124801482793059)))) (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 53331750395977))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 50796579) (leaf 54494462076))))) (.fork (.fork (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 1183547452611514839355532492894))) (.fork (.fork (leaf 53778831) (leaf 29140078370853)) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)))) (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 569))) (.fork (.fork (leaf 426730054437) (leaf 4587977)) (.fork (leaf 47235773) (leaf 132507192058031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 464718308107) (.fork (leaf 114909770817677) (leaf 54876693))) (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 50333204542) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 52822711) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 47978187) (leaf 57088803)) (.fork (leaf 105015105675311) (leaf 67627146567723)))) (.fork (.fork (leaf 16408510665058967587) (.fork (leaf 56171187) (leaf 138001394393243))) (.fork (.fork (leaf 45501833335) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419)))))) (.fork (.fork (.fork (.fork (leaf 107211175518211) (.fork (leaf 4440573) (leaf 4587989))) (.fork (.fork (leaf 53554823278) (leaf 639)) (.fork (leaf 4530727) (leaf 53332555767885)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 45631544647683))) (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 4276521) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 51944013910) (leaf 629))) (.fork (.fork (leaf 4210999) (leaf 110512261111943)) (.fork (leaf 436126442177) (leaf 67627683438675)))) (.fork (.fork (leaf 396124676821) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 124802288115811) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 58383297)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015105904687) (.fork (leaf 85214231765019) (leaf 15971660945005240323))) (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 653)))) (.fork (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 653673446877058986333161201670) (leaf 4596271)) (.fork (leaf 4489675) (leaf 56892171))))) (.fork (.fork (.fork (leaf 48588161060) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (.fork (leaf 4555235) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 599)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 911196409186092209084383756336) (leaf 53332287332425))) (.fork (.fork (leaf 85218258313243) (leaf 67627280851043)) (.fork (leaf 119309428007063) (leaf 56138415)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 671) (leaf 54122937))) (.fork (.fork (leaf 53331750412365) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 455590388467) (.fork (leaf 1084509830362490931463398277174) (leaf 53332690051153))) (.fork (.fork (leaf 53582199) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 89620063739907)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 44535523156043))) (.fork (.fork (leaf 125909315919971) (leaf 46440415236)) (.fork (leaf 792339655980340863884071403552) (leaf 54680061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 4301323) (leaf 4309293))) (.fork (leaf 4268551) (.fork (leaf 55433817) (leaf 41877512257)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 35737416605713) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 124801348558915))))) (.fork (.fork (.fork (leaf 54335955) (.fork (leaf 62128917192781) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 15976151900248694787)) (.fork (leaf 55827081) (leaf 4555191)))) (.fork (.fork (leaf 43488321625) (.fork (leaf 440690401997) (leaf 136905641074869))) (.fork (.fork (leaf 123705863905425) (leaf 4522419)) (.fork (leaf 38655893521) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 132507191861423) (leaf 54431396159491))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 55024167)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 50735906884) (.fork (leaf 130307497681093) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 69825498701855)) (.fork (leaf 53002939) (leaf 467805692693))))) (.fork (.fork (.fork (leaf 66526963769417) (.fork (leaf 26941189365777) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 138001260044443) (leaf 4342113)))) (.fork (.fork (leaf 681) (.fork (leaf 123709890961617) (leaf 66528440295513))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4235779) (leaf 53957525620)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (leaf 53746059) (.fork (leaf 138005152948451) (leaf 40133315338245)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 4555265) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 4473289)) (.fork (leaf 102814740209691) (leaf 56711925))))) (.fork (.fork (.fork (leaf 47245819920) (.fork (leaf 4358465) (leaf 133606032564323))) (.fork (.fork (leaf 114909770817679) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 72022508003331)))) (.fork (.fork (leaf 65426781003799) (.fork (leaf 4440517) (leaf 100615582834823))) (.fork (.fork (leaf 42414448713) (leaf 53401953)) (.fork (leaf 66528306044981) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331))) (.fork (.fork (leaf 16512158879041675419) (leaf 138004481728683)) (.fork (leaf 4571545) (leaf 56498907)))) (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429))) (.fork (.fork (leaf 62128917192721) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 55990941))))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (.fork (leaf 57826173) (leaf 134702322573365)) (.fork (leaf 134702322065461) (leaf 91818415939715)))) (.fork (.fork (leaf 390084141765) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 64328208916533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (leaf 4276531) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 817101480593356630685620125706) (leaf 102814874558491))) (.fork (.fork (leaf 463107498759) (leaf 4342033)) (.fork (leaf 734096635537178628) (leaf 4260217))))) (.fork (.fork (.fork (leaf 831958574674831012416107118608) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 51272843340)) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 84122371432583) (leaf 53188935))) (.fork (.fork (leaf 4334095) (leaf 822053845287203942044074016780)) (.fork (leaf 57252663) (leaf 141304224751857)))))) (.fork (.fork (.fork (.fork (leaf 4587991) (.fork (leaf 51517563) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)) (.fork (leaf 56335047) (leaf 124801751228515)))) (.fork (.fork (leaf 54319569) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 54628696190) (leaf 132506789404873)) (.fork (leaf 55810695) (leaf 43354087511))))) (.fork (.fork (.fork (leaf 1183547452611514839356069363806) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 99513654517813)))) (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 54893079))) (.fork (.fork (leaf 132506252353681) (leaf 137997233119339)) (.fork (leaf 4211027) (leaf 4243797))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 128108474425541))) (.fork (leaf 452637237995) (.fork (leaf 4407687) (leaf 432904823479)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (.fork (leaf 51337317) (leaf 85218258280459)) (.fork (leaf 62129722662957) (leaf 16404006515675783203))))) (.fork (.fork (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679))) (.fork (.fork (leaf 96216999387271) (leaf 54155709)) (.fork (leaf 1143923699357457876775989264462) (leaf 475188568873)))) (.fork (.fork (leaf 4465183) (.fork (leaf 96210421899279) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 118210990497927) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 66524816023605))) (.fork (.fork (leaf 4555249) (leaf 68725987057749)) (.fork (leaf 123709622395033) (leaf 4407683)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 4489709) (leaf 102814740275227))) (.fork (.fork (leaf 56695539) (leaf 46977351692)) (.fork (leaf 4292929) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 4309289) (leaf 137997233135739))) (.fork (.fork (leaf 72019286777859) (leaf 95118829920301)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)))) (.fork (.fork (leaf 50436087) (.fork (leaf 42280214599) (leaf 4440541))) (.fork (.fork (leaf 92919001391241) (leaf 53385567)) (.fork (leaf 67627683438643) (leaf 53332555735117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51697809) (.fork (leaf 4391277) (leaf 138004750229731))) (.fork (leaf 4522393) (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 16084238292916330507))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 43891023967))))) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 52451565)) (.fork (leaf 708149458509379421723259224078) (leaf 140203773255855)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 48722395174) (leaf 133605898084451))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 1049828770395719859609753681960) (leaf 139105067032699)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 55237185)) (.fork (leaf 134702859460661) (leaf 40266702889)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 52642485) (leaf 4440477))) (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 1163730740281207899548793618518) (leaf 56154801))))) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 443375084243))) (.fork (.fork (leaf 57990033) (leaf 76424849481731)) (.fork (leaf 1257824460501553204927940493436) (leaf 50616333)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 4489713))) (.fork (.fork (leaf 97318390276241) (leaf 119311307448473)) (.fork (leaf 107212249784323) (leaf 425119245087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808201775) (.fork (leaf 4211019) (leaf 1218209169838954549289179250796))) (.fork (leaf 14844950634499) (.fork (leaf 127008827564131) (leaf 46574649350)))) (.fork (.fork (leaf 4227369) (.fork (leaf 406997639919) (leaf 58384671))) (.fork (.fork (leaf 4440571) (leaf 42334217674757)) (.fork (leaf 625) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 53221707) (leaf 67627817787491))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 62126769446957)) (.fork (leaf 16084304263614980227) (leaf 461630923525)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 445120127705) (leaf 53331750395921))) (.fork (.fork (leaf 58219437) (leaf 53332287348821)) (.fork (leaf 140204578889967) (leaf 15971647750865510403)))))) (.fork (.fork (.fork (.fork (leaf 649) (.fork (leaf 30239724216359) (leaf 861672762837914890463374573596))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 52271319) (leaf 4407755)))) (.fork (.fork (leaf 56875785) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 68727732084829) (leaf 411695833851))) (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 134705544192197) (leaf 23641312026627)))) (.fork (.fork (leaf 4440501) (.fork (leaf 53025075) (leaf 48158433))) (.fork (.fork (leaf 132507192107217) (leaf 86322064891931)) (.fork (leaf 1010224360840251973481320742936) (leaf 4366867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 443777786579) (.fork (leaf 140204310323383) (leaf 124806046703747))) (.fork (leaf 58039191) (.fork (leaf 4268551) (leaf 643)))) (.fork (.fork (leaf 53762445) (.fork (leaf 57629541) (leaf 4588033))) (.fork (.fork (leaf 4506057) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 47380054034))))) (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 58384705) (leaf 72020360585219)))) (.fork (.fork (leaf 4473285) (.fork (leaf 118207768879239) (leaf 633))) (.fork (.fork (leaf 437468783299) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 99517815234611)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (leaf 4260113) (.fork (leaf 1105924) (leaf 54499815))) (.fork (.fork (leaf 127005338427527) (leaf 7129)) (.fork (leaf 101715631349911) (leaf 458677773053))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 4243805)) (.fork (leaf 138003542139035) (leaf 52631811)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4276581) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,208375811,118368613908542942973962,984185451737702101558333462,120139825651574157971480,984185451792022408108281882,120139825651606370488348,7826605089579885216636440616,105665760641232717844521,7965368879938465386237628460,8151543455005983469279744062,7150500046082505088912561639490,14183886583664709,534221407311680038410779904207589487,127596536662731886708,7824188272165554867971133565,3961659608259595000986059673727,7850784640197076709814669440,14383355602768001,24056914305658166284427,116292382422731106390156,8451416384296620163979120783,8448998237527640862274719889,8448998237509485726276882578,8451416384296690532723298452,559878120757257931113495510918467764,534221862873614495430721067085303994,126803903128046244036,147384471749,8212023098997335974059544782,8151540208379026496398659791,8313575523995877288760840409,3822993396831870252159535780058,4476666848432160529054060122331,36775956700,38923702493,40534511838,44830003423,45366939872,49125495009,51810177250,52884050147,53420986596,53957923045,54494859494,55568732391,56105668840,56642605289,57179541738,57716478187,58253414636,59327287533,59864223982,60401160431,62548906224,64159715569,64696652018,66307461363,66844397812,968393193505261577408757,1901354979574,1907260625143,127989809984170758393,70363060031578063471875343061251,15624128417435908,8451416384314775299976958244,303476245283290184458277161,955101557795416447226155,14334971185566003,294730552366121048411972594921892068962986987839,1761687081280,6992121105294975251100876247362,150605435204,145238757701,147384996166,955102134256168750649672,7962947747192720407858614605,212692057483891333704539002773038960974,7826606123750494640187478352,281811021314179117142555161706762604881,114098213202,121467850038112489811,2463656842777964313026634344573580330866320764670301,534159391467471998000528557680464223,118260847290719539553,103009051139467647226210,121467608145554379112,117432083801528930678,281815159004974887521045105129060307349,252573684006177816238196290913606439318,36707420012992371362173192186906331660259751,8153984033592630577723019690,63878578895476778484060454490540,12163081962519085522770235867082249960479127441717462569390,148461097391,150606221745,1840079802802,959924146214113622600290740,1526123750101429,65422842598988563330367639097786,66294352386645471043896622551486,66512229833559697972278868414911,3644632100508856551023087980992,328339924373105307060460657119346495937,89162127092199144606650601701643293897115918668228,8482855539588811134073934279,15324652449206728,1797660381643,1803565961676,15320253865824717,2463658805243541783721470799716788323922133290947024,1031704150026294503215571,69236481321630906087779769586134,145237709271,1798198039001,547203061275896807994572297112228332,150605697517,148997968366,122729011869162672623,1846523040240,1852427899378,121503641340619854323,1834710438393,547204642964321494237735990539948543]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 46857083879881303959679481707843880184524265920698962138929784518696271554802293411788381462497357880514511408643774945237098540338545226551206695606019697035140317708603716783086107892390589514286746232142635349566776041387516637799297430477183882221928259458665982557982047862638634256502801024852560937722866210950313892860013987640906824578761053218035916580218155410563500132426327125621451864517068652449893257505754671229382295492455489348504796834204196532601485949774675215192684334015713172165562060111853775102325878422427049405175470244838805149328320334640746738153884584794255576117959518888695041099910644533399188493735948686904481454793582718861978855776664472681643339736000708889219282359042828560339133066801088508212748594637345567755159521110685594483489695817573827067308456911340214568615257701833051646146649927014384417301860194830919945263186511743490370894150927440188701858915215692517911916417533876008816494499460673538887904073021877133440936886633231773596891819061699243374455072923524255168382907584494493190840196083328015007754372922701120074063458395650286705587366553414315721458779719595868025446419248353439398585438357472806070257113786593856445662980210944752536462330193453820117808405412086684861231766902139777952024970360021644110625951548802275282885069569844520177459779977417387527948951347896957601167428805985782076427285379905221539384047958221881792892928036051394857172809328102080142449822852411795461508308169159131982160807627592829265414037108555272076186682780120297641106990384097700804964104039923461702673294195582537912781014081782921539449497227511646724034457911123304031087156576199117989420842796949521774482403474911377042538537288183944659335942686208073874016236871361449755689428204181534038777956166301079920687295657166268451306236915340792482318984576553922581994003630347120507451177483701890269408635763873728901485145636305446704399273529197456626975732896056675170326184790803902255764551028519961983930343735916683929319672670965662483793413896858466972044836032350244167476698334005193720485853070685518275241139596038252177102829407756566101131067429489323928723484001080662619650543229769639660966524194426147183207419771899323978992772811213065081669320513079424751532023529360162613737216389364495325874806862753655863641044550527650745861193617910666735441180445631501312001925342407211773707791865519618852023006898907357621255364591492594607299408030010175889066605106627213783267006320575444148097452994811379792697835905850771909522919262999908077710022755561923482216755402837892410824121788845143360304994260126374616616115017098552791887477518545850610936261882485086469811818543096838554502394055656474476907158683392820179932830701793318281176631370896658359045286650879717134081324234546165696523786385876067922946013956126783225263551899489399175685247122667751411881639340798303505588524003718628497006856357586660108262466128254163808694392903292954746972989225655289151091793888921802543164746469860595415900990628061848181186567114547082699102052923632725035174686429473248427309348074252759607279866394974470697166607044795685783922709761331714059985147882395822952109766034225079483212388456776721579193634088332575771590)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [66797251107861335191704340107777,15223485031092748,25151980588367353846827924534792717,14682447462109714,145239020051,281811021314183953288591506789509632532,337644682622688423273093138116352283159,121467801659600867864,15421421283807770,148459786784,123125328636371276327,126764729727234609709,4721985020816235739213540194724495856183,88066000847858773580431274631656733483131696583224,3268289863133344097525284803129,70581075010332554258768285504061,147386045002,15025548778312276,148458738265,114098475610,14928779943711325,122296565148254540382,127161046494980149880,1051739115552189626389113,537896722542554246767406814519726716,546821161031526638848703190559462014,128386126751916298891,8451413137669663191098036878,121503834854666343058,126764681347112178323,123918058929422537365,8451413137669733559842214550,127161042247548441239,3367337155829698736964179202712,3367337155239348876812875338395,4736606528769869814110629977566932472483,69235813985132034476676201386661,1870148244137,41945271053836209382297112546185899,15122317612913324,3268289863133308068728265839279,70581075010332608579074835452595,225985960004830868458990729612585734836,271179793743935201531046476141237637823,145237971649,120674974606304744131,69235813991036703948119510979272,4736615763168766612058005986942802563786,86176731852,26774078166140795978310241201787598,549169008486529847832570688017601246,14590089022247647,43893531317140859200334999466349281,281815078043705989663732045959830704867,15623756119839460,76006292801014731719675900597689718104484476097255,9278111914186368618124499584624895065051239146,334986226591506927531424716490396046060,148457951989,14827588903342848,249914985150582943811691784691282252546,35861928506866240912884289430700231372149517,4479511571461432099131035019979664757519,36707069097369599587211592297599123738170156,24015571421208787734643801228251952,1798197318449,1804102898482,142011306803,1051739561584473791107892,14179337922351945,34400759437766595860423767918941044,1845984662390,196739374185455023465907422772568724343,1845986104184,1857798706041,2579132422782734257734509534039403179890805988987780,140938351494,42269611266746657269405941041075080,117432079554097222537,1031663868564554741027722,271180036934751020713509114522490377107,1031694024579704590013334,4480888184989350115097047271091000677271,36843219267795362675362925625846749074658215,99063206824,536106819702072615418577867979723701,11169770107251326285539671824260453220454534630787237284301468963777,212692057483966287548131021742082003908,7932994252207748412946355141,3070233959825051595828614075334,8451637450077511537241461706,14836409692427211,8207659807780135383183833690955486638293357521,311059554541992192645243296406311113686,233962301564917945434110957298978952151,536106582017585072625565087347872735,961890536075293865645031,1417727244729100885667570807927658789122597811159008866184827893,106550753803287281112055,7882217892044493852751533050,4479510922226254375991920609683763729405,8366784493211724619180774399]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1693256223966013630849176430856548513364503060575659154812451725627968595423942581995672378238299403368088345182815868188577508331112804356422477999833794070494500418738572945879830384710724625795765628227752351334821236582430272189347018825136687870567415107967209551597821443852280038884190197057485220068610922605046469390224559013902046664689300407582810850554073421812827245724656635047479972867254460419772165252150668633365767147835395159672181785627214236102364743650176244804047907510088522527826363919508375397862162404742989231825172588966745096804879969614283036124167672871743593903148058443849197498674672847140416723292201619954488434586588881603071757796843794080889256025991220154216898246543342753053891993981912588416302501882546159052892983614992784169077500421231582692660953816255295660884196151598466721049399894269745253062347293270741388120845095126965562333248007047664054680534762045036563598064296863626167225441631050461841598990431663892884743616653777950363194950746422170673757269708411431692328401098269316969543754565986353692660276178078937130426418983082841114572363346071736220579805765305974954585022478159395830371288347860163267509034747100078417752885950227625461483495125616871754203171434785019055077412147847795242029502193349895516375770794592444106444411460515399202312065599354681658899929009161885478168670879505255001214846825980058415430239131161508626495322998944842411544430207559882377636678021272752803394759568132740535063212522670719332401834188727230870784520403418082374598307182229039550865236833898324576820462301081843213433204068248356796105892526023599774847699113935786864880832231266934031623019524157922045343173423528180308918692242028262589886857159903552196051231902002682335777693744855915281329786274387716010404217048474794528186808797892650209053856747006242487234880749656911106486940420223040646366708441265963812433519216398990889504714466873491839430009976981625679248485086169205302457913868601137268323655405378355930024215882078389225721836213794411632030353497668582973373812370368362552823297200008476131905638825352333827388302004392004697415804604359472253176277038607317505879077184590002128235876092388113012140059882050056429679020618723373599908445456114917840460852014432388861483209863750077290465801423845025523111367179089490547844809690289358308766693512538070978447313248572652909436086074007334521170000143663355671283665630708776771832529078670067289015882310080424619063833829228066918446233217220382889993585529925787984817477524035934447688540062148468878913984766430955578456005621378228706660073675004508791543361222168742395485414029170028294847869010898632822683156874242891702555523320853627994260002507399321531790813977692091625996285835784770358166016101369251706912899941260718141415493975308144463682741183444902079071464448397161951720919589984767284291616030769071723253505281974283757905001995686972916818161148021519684494955099274055621284576173723985624748098775762850950484224685133273439719738310488347214068751592876050613371004820497107463006349124298433248752491810323529275125408041938769906679307247638615624234448277863888233207859358501173630979320110849912500471696048738964190338143858251261500635016904537102871282470571397408446486666858925658024)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [7824188272111236793998873666,64551332811331583524060245627976,962184530918231123268684,975466186651302000432209,961889382942683026265181,962184530847862379091044,536106185857429688190043052832822380,4511412394164706438198744147927263974512,128386078372599272568,536106185867101094746960086230471811,4511412394243934600713008485520807924872,550547261485547498076437415972672681,4575714142308998702820921644220,3971546201546115885147430687935,4511417586620021298054901353610681095380,4337971620718603565688125330645,274454940333379726998607068,37971137029051781328765050830296285,123918058931033347295,4912455596463784758257938601184,303467979844908465599124709,1535223380142029082566175331558,8451637449356935600889205991,150883199098559647361244460374883931368,4199311454362698736779508880617,2931588308253025844315112641771,30506536735829361033118351235912940,40891873363221060489675868710016238,34400759437766595860423767918646511,24015403004543931401038843736167664,25962752096817538778953089885312241,38782482959815263049639250856088819,3961659608259324778411347678452,2614616411533125878225601500405,4516285764802221305012859180278,2693854246634682870958395888891,236621000826574076888484617188686304508,3248480404358026903089244673277,3486193907448908483640414967038,3486193907448872446047302980863,3644650234838872628229737813248,3644650234838908665822849799425,3307908780684086572791647114498,3486193907448908483642562450691,3486193907448908474844321944836,4991683760158784831759117456645,3070166259093691435659924542726,4516285765982939033117443495176,4516266421989107470946063881481,4516285765982939033116906624266,4654951975344502349295367427339,4654922961124831598195174479116,4635142517454610866996138087693,4635142517454556817199781778703,3723878398533872701730916668688,4338039321449963725853593113873,3961620920271913868842934474003,3961659608259595000986596545812,3961659608259595000986596676885,4575694797429831507103957062934,4575714140242945341170752361751,4912455596463820787054957565208,4912455596463820795857494086937,4912455596463820795851050587418,27585315112239720600590357585597723,2700746729038265354126518819207201166890273,28558900489821458297975682296747298,117023070021413377316,958948245615970334414117,1658595284263,1670407886120,1762224018729,1774036620586,1810011362603,1810548299052,1834173502765,1869611308334,1881960846639,1894310384944,44947780779418154409083135273932081,44785977091124784314196519618745650,45434994447018386152554990564087091,4736716539004507844794726368940751525172,43486734183713736334517103643923765,2918428407213271075427887035313955492238646,356253467677403672176368504069425141047,146312172856,146312369465,146312959290,44217990394058842542234905365321020,44218069622222537542325996582737214,44218049870799285927118155486926144,44218168734806821381909232891008322,528804429274476887153904025627366725,7883151592712914041070687560,139865724233,139865789770,139866051915,139866314060,2836760639152245844196677129530331121489230,42269690494910352269497032258491728,42269789607494636109080268566762834,138791327059,138792244564,138790278485,138791982422,138792113495,343618012935360884847644034714212701529,343625801717446971383782336996761867611,145238627676,145239283037,145239807326,43893095480028267547037878207059296,45515688248320401180953658309940578,142549751139,144159577444,144160363877,147385914726,44542588175880964269109152603313512,44867086978116139380684467528078698,148996068715,148998493548,45029346254945352744076045538366830,140940973423,42594209048568778996280188279068017,142012093810,142013273459,142014453108,142011045237,142013404534,42918648374063510722972253082228088,12727984184497530,126296249811261003132,126332283006326478205,105505047856881997184,37197079028237595212172121069672095688004994,37197081686693586786839570155744732947518852,123125328637445150086,124314472455802131847,127989809983096886664,8615846824533484254498002313,8589250456465924819005478284,123125280256248845710,37436641802233923252451510422413016398140816,37436645789917910614452684051521972287411602,37676208563914238654732073404262892997547412,124710789224084608405,125539504332078912919,2529138307691263909439006995585380451654080288363931,125503519518209742236,125539552713275217309,127125013299914675615,8533633080181671171888518561,118296880485785015715,121467801658526995877,119053577583770801575,119089610778836276649,120710959421247788458,4450268961202356020304228596984347465133,543652193074331871110774166021543343,300704261058283203161147787499299635428119909809,106333859726195037619,107162623213237900725,107991386702428509623,2967424424514961720574726897470906058249658,2918376566996897089710571316442212756526524,2880264941901751981802673360409854716843455,219333248505396126329505793352906413505,4476666850645913948481252332995,961889436930902973355463,27422946905149826026989548906583498,304413576891686010984105447355374998989,304413576891686011279253352534727824848,38620203875945421084130091742369234,281815159004980933183323050757121480148,34400789154372610601545474997753302,38782482959815263049621658670044632,40080557174451331428278888808519129,25962128096456232452716146101065179,25962752021863695240988312292726237,25962752021863695186934120842270175,25962752021862809743218582783792609,22554891247293665041364514097960419,28234342353513698030934110197618149,26773998937976510772478590708946406,25962752079892577412434671959021032,34401254644007079032566122948040171,779403795321929822724453896573604357126246938432740702830873521271089501677,366887292624202845604939561667837629935,2983763296256173720537629672996855076001265,2918412455503597612644984853413215176398323,2967408469316297797656129390274429104002550,362234994638955640049776236956856423929,2967432401262328468139465179081774431311356,3054520755248058044302753289776961766135295]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1856777656903978623585628818958748974934729355491717034475757040455671924263434105863733198499074918220109860698442334506972237651831543292130068505323227373309069959369558253517948656507916929059205085982692506781243321102493902192026225227614943725786933528502408036385127072931964758508657042917158504121515965245862419364247460046836985223561070687176814573818345247523736461696421542714651879211533416332773874701304823637312071686167844643380468234087812725593116890951465475980676216409808442746438521543275970800201774351187669085784557311623176072331424166481674694758121898824979320738138943372696376666362151114992365025051141758453724704128455572367393625972022312574499857757384777958227455478507577066758722941390682909935602316056076674717574929231090986094600564231708105047490769959860850322444516611914725861317250192863128775939410372404311314783796339045828991238707113915802812281982948990825530982094263722428221694918566252277652420243551997438065049505699483387247913299522935396730347790538444155428210067507605552866945995501502276885358166327892837079793836228469580196961846187738693768002704481818625481473701885336863930146405739368814489060617320078395752458354642920313570992028217219818534664155805462597727980864066991011513014671943709331986040058953565021993376901339878356922800714912946770964731764176925074142689212881830634580209450267616534982307338590542985774708705138797284628837412352841618286257706964418871593490010060231826379208705480859587303101849462448268163411438783028526192959440871144496405399050992703449389514878405495012016340562787444786880904017270286146334052677630660978445101567418392768119526195216986431969495852866313887744898063383528583974338551619954743718407862331751914084874491390189375529123890976690140272921386255915512635611092827553420645941497865516926184140560600509162130897865202549412286293962403591647699772585937739607860510148494125130734446237273502388588669361869843350152265463366503618367292810697918891237614959697980782204782027587087650689942460901324689396678898328618464459661508429519030293990649172554993799721880349522014318247390480747958341438730801629437575955911787832533857915135984965825191136800963307165319311392382962036332728689982216567237335398584111621269253235462505634326024623147823300030455997278503910197486909683791401106271283249480385188582611811603897831938182115752778517704614447990386716778503646078849489035956146229825798225491178258987368220817915934550465429814396149710872102318707902853572073669454377453226208098483564326416217528080319294583704663711344502969089602174344775364929358546606805607333437797211002848675989644356547168829752421156645685795205636854124258188765394988595709127339868064664178958203990693760033571184542588877703126325253223552237005969923734804516817520586175559943315847898436401975829928696755107817134519423593961049310042407858578839669450086021553015525697246044564291112120941829752820734866432860739984911546191430747441009777197633977776163947222491111782176572874074152587026239487955793806783718244163878012226475457906140309488922574424627309503580289840384114247597123380612792779796656156679422435033288997022037793724441541156861787402695707868570968173283648259346466826959226819729781549260336522976976134741337921250264142098647570443433410270318132597548528061191374960963623661241317508484464750677662922105523078952884885052645260074394409523768109518435803022604323726862405052187519728879508200159866853266141177639215656280427796407464436215948980420421315683073598938267578176999242780277405113117535237210586782969881237768230352899323238000278133401729847455728692236708410604210042429292283236810224920955818700584094028402261)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2858522758925512443075430922505223971182085,212681753306747125441132805437084669448,138254397739697641925968771811759232522,64571128972070332802779479938580,88065688626536958410237262300772928968253761656342,220668399459952862018772237913366631965,2447661063330048512720323292452462393105861922887200,19721992341941682805469672339437155862404489917728134694,64551319513147405644547854800428,8262787652649976369115895342,290715481831140327959910203487317319443428775472,271180036964486970131713954655714940465,304843548426009376578155783296463273353378895412,1051738321682768973370940,38133128897534620452421466362975805,353930219668026157213658856415393150080578,314843668570594936916518883328865733766395893321,8478009210553279853588747853,64551342486281788835875235403345,121467608145554380370,8151546701669182551683339860,8615847119681389467405227607,300738741180653972043279191145159495960018130526,4599141441807233157337526876516059813474,300738741193282206148477535968473560880278247017,7879797824778237771868378731,7965365632176601307259180653,36478394029886745800102041111750041466410609,35977498385779124381879083749175019337520756,1051739150345117590460022,8534839054684247048303482490,536331471165347983835383557955622527,346273872907291947653019630327359215270,28558900526089675608296515823441575,28558900489821163078034899139008170,33102714905885143372003351259256491,2512330191112401135062542623814961297692909079991982,67237149145333539506497916462245638615176317769393,985574056089770304439594369315493324265141,37641933693393025962189975419474483621978660713286399727899813715887073789085034327365136344642826868594018706488268996459960329148363,2512330993939240245216997204465560945550660976351180,300739710484288531277291737538220368965737846737,70580908382810644895949970020308,308732605535057892321870739694968701036682909659,40242836246231324307301269732038620,739428556906001872740320223672586820236189704101763029555015471785907951591,8424816769656296485252339688,8478009210553350222332925931,658560318515705160008296009703722559315198462221195245,311059879060554316209290791732513970160,561418633033104793423673142661978097,22068053987224314990913578076608499,8369199393371902084001929204,308732703574264510949399110080414947257050306549,4333808419854371565697646094834919905272,64571188210913269085731515635707,124710547331526498301,1041729107541934894618622,212686864563096509901100008930368526335]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3219383329628444452754155502327458574164305976814276172842743347170870587183160808740447268862418678825941666204722849609356657517700276381394586043774435500497075772538422191667123037525225020196099766111931537843147511402922500000254765868169235947910891207800121573851784495975814759112092169198060789288416017813812310846095332320259256709366903189474898774123783707394048962659234937381171049868202183518977084830163267992337366981879186102300261031465264365355222761301435655336505341780198634520170955027452885971178051804912360578773234830678185915327620616942689467698428238975277137437961888189529295227903834798372854995255283344432062625702943777535196189427081310063314655490258924441412005116972869865397727260863089826597307542519355797591947363827551576864239872515212869635307397515655228427476849865042131960218722329634794995219966706591917209492366309443441944260851418628915364257370007573041623014729229210401726070428583835720554345297748210166869845563889942042506802947185353025476950047609863044650593285998171286001688179283225630584910007568691512893703835598172206925373507449588322236544342026954177539042092129307074225370213605591927889174410714196605470594209524402731764259592441241900357358689873388320663310435248665767467002029105706707180233733865016627039920039734094357330283548707268657664951419438551520527567630224381783008064996831563850137070984095775062206637384524757542041835154903513514704567570260262719760154759233932458203725989645492483974282338791007356475960863934331893154008149621016415214982648722614838590109918175553814520043588323765216541545925563153161311598373054912095503812216805085776949989250234062520121671345914785047421741254089079849512952821597936670099724424688841912426731147152808119378066260760039387443350587503751860902434231997248694621683545514278041690959005092121153780917309725504261323596095608860384429639759005893571240996077927287463228353477018070895723027674216956687230850209283132630876809692583080824333842727482453398564551998544321789026081076762781596309347260204846243898142452339275979785520097363482013410763577675304521304523525626125221160460160908767747967446595994785491881991314579446656628926510067977496385982434255550272664299115322396562588805686246438372504850071971203039529448527842477252206819961997892693832664354329978721990402589111226876475597789489229345260997046776161017220830350832964351195358767267423731111914067034121856351930778482020084846331826148971983471609393965732081462863158557152177498379423521294421973456799471986879217075871385640938010923385737054447730679513435580325420418404660957548818983396204302763765842603728472201604734123839694805390228532562509964597327631442354288647698508983471975308844311135715355804192833039696668212049168378166178513920970172366502872259143294755869585862748102879773105257571612483719238040647833516658741275906527572505710549122878404392140875508112054125314989105770927089773100665789865196485969695300954116631817970376180018062653033940054)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25962752021862366913267822138202112,1051739150345126180395013,29856974723800044138110248872810517,124710595710038120472,696951461847864810160153586048548311799874,2602648374532559953122909231246331840600164,960849641933432878876581883946120675727643201126766703,308768000409546273543840592496211931698878584961,29856826167367519415952051579295876,22068054025910384210657657361930378,2967432401262328474184832146917868686907533,28558900489821162933902118877108372,2579199332930313723220122694650133339585197314054314,2918428407213271075427886747050593991694635,562238000335197785868074462247137960396352070109672989600461922412052863738112299354682892034142434859316,27098319406721837223013787625789749,37687088295059738174226829590446479172016446,64551319513147369602556696303935,120309333018770789116161411038318926147,4391781955832158745730782978130363652423,25962128087993308903481781278218570,271180767418438420582623331999615293772,7882217890008741476854536525,300704261048978607190653374322937649750687717710,8151539913789796376506341712,300704261041003239215943878200017048655418726737,300704261041003239215943878200017048655418726738,2967429076082324603288062675563905038326101,20721101816389476798941586097757677148084473573008316762,35536663516926800410136914683992411,749675166968842630809216709248704978763854421934601258613115722540236511581,412138281568557834962111975052840291155776875757276517096935963603544320250385143011682,8832129679317390516057406966863084139629975910,889033276969251199371915828103569751561429202558916972,2482854356379633701165256825573220401912181,1892525966196283595950999257191378091921352248472800726246591048834374954237667495553383002912149576055,4333295112513194257991554461672841353599,359574915797112685091926811352596945290,346273872986520110167428100701165328780,8615833542823565050775148942,2480459036722801457340908011231640884652823137065363,308768962958697656911332836758966679195699222934,20721134342739961807856332660203071829789325906145286555,7880733741073656192197302685,123125231877737224606,169747532470406839841972484909579162537610561675402751875500,2521395088601176248318687021396449200154801662073269,108675340415652064600886515628227191379701634138388502344309182,8369199392813455730207988160,20457631153904015286073403430413300374947782343209884103,20655284647200251009810854639005495208840503657109068235,37484279964356260222635596507978188,24015403003335005581428613681813966,69907498015659915682935819311571,69235817621356081910089396623831,70580937397474190655024633321949,70580937397621764607614309734884,271177359656683338692977124710313368037,2480459036722784841422815458137870621489641153468905,169747266062407755894324585655184111767641989419800226535922,20721101814258759264443919147361341325735081867378530806,5709606052523784459273635838543671589771319804,5896410483075516543218973696923689860740734493928212255299537480247565256595967]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 116320704540660825546845214703647809113908488936990824139235954814187317338032954892200256584740663284181401359163107497843582455252412444739365935870696795715609151909729639152040856991060092718535990299875553219051377888314000341766180347100464457105326487028543709017004900396035775078541268624993625103819934738400224964687137164138959408480384983073581410224459627235541043418556437664062135819027893979069862083563258003999161939352094788906335607613910864395336756946371848191808033761949298340095139831074320819862694327968665988338183738270726554257432913956349647305913270879949272151786334132560331298220232712831624292810498007632058728401081871716927216685847941177123040920759916969345409450495339556834420061566210709548592406826316983548397297401467592463497630850405727039477919987144173472885455448373067887219981008860248954225995011177002547103318981419217585440480637578863967790051976910370513756070457017330413504079924643589370228466296313401733927313311780051519898718728187080871773849627646295278344223632787544406330751522972848680166216599513919293407363320541870258197103295632385372230467999233317528496410311272841793429500532728497799871520228995939691213804416229771441869698059092087665820518780126084033245576933941186943324561620725490197715819767324652439914300309324895098454464643642588780242464020450340997018308381494726143029218121947854792611006440681672860903732500257023580378452985745843649047242419703024388390033904394699593520878344367608541588215314340613686955752984829903229602425140118338800284836039844813766770481422337006324895009095144377776745005155825156761700493588489565285436838715530860613197905981524579526377176035563687316605212146195378442404910894279053090920727601255559330633304108405425837383694656619540398996307283361411485942030999184200098403357503704304000090619058624963798422434938021930620612868991860688079541301207314428752297577657010857839046416328328731336704105661453871725159571152287213493521158193134990918108506534747252932411241755810132991341018835415598497548332216560992389455916620448322868774067133485381560547285503858082191328161865999604450424349780183428030266630040905762457872012190866748364747089960933954846071181041984961830594437322377378574412409848621230206547250962054590743900945699696129736826777210804332312666418651651105396459267890328503177341718928757559594718896569721315028955793569157707233500815511313889933667938941087109059256416503932041009294640338735830334945979239176333200702162032005723051026459448025635781018274348359364023851489562814014628521821809640899299964877982236391635711125653822276384782739340319578131918970009050889375118732672533104487724644976609049158610283709203401099304890549808330175980631796994223782036595602782404656601782181560240506853586919227848383419641347925168382249491087178814308720577642372241816142174902313304388904902465535023392277424897978990171568463310070544467272727958899072674426619229208551906904771334464086542272475477587930465652049478413304738159192584228743567280432487024225685230256857833510014162614747785625801476939276095112)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [13560244974684843428190358614485260698858672764759021033993,37571743896668241697119418821467358760737312,20457623115645009966107353310146720435391174235580897825,231021370558785811628082526411466216778154319313975954753304870877707351326150776406359494505896512,5476927236468394126439163894337,32453915510864816127593618721708610,6365720929106707522098057255088429392383573639419284211387578252907633392589385,3179184780067605682460779092562,3510533080149029101792497705477753534345376796854153292250807866555584104671703163507677838,202927369216225966083305264795526495806722282977941212489405388233899362080618467937753748,233762689097161990509499169445654763119441162917295772900829252652913181570012009177032376712308694103735726338437165057361376047204940093674074226561471346157112601299191417713511494687398,11314556430733061912680778389884656630324796539225873380220055165612,15400596407715605381706138568271765367786330909705616872597913349879810056104731760767684389144982221593262,29856974723800339592255804840254128,903428608739272083145003380616246707714576750944096448373854411448,244588336937363919459022250847084255931,38389434208017617681868091108760673359175574457984057773101696661207763210973440954292116096622004227009072728500682857469193410943834,2701316018876920800996842550279465031677388790183511240743893425219324490195754941550548694073442285323950127788522764949166103010811801450965217265603341162390690180951754482624155376854663257991096083920972732077998159653524052959,1416322353307189982340810700997973581278925078789941976141546629501080646271843355531394380286687292710498371208361191000032676925336276247806213909224428,1080638462709210225827330805063790512239051601831528746402308067903581854436209007422686381555138329543644155094047406353269169534578239005969866644221018900989709861720078614123748242110500686579649059839]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11824121208688649687022341181527076816415091955648871664494327911431394551244752867964338012469953466231939930727806690101347621597466724693912815583587974092149201562110046355791161538564825464510593299099727620468008116388861787181995960594637169080865268712186649238417533548060289591044198774081533290029157163488649526253947146842484935763216330433081446835808562305238449590447876129488906319224174155433157218179728999246904037179459127870589960883995703157942960399155233071320922619526499192410333940703505975463419648270344380780408000551388541298612869431060494439002945548074150967169784982591505073423466441608317780283045900839852323569441969615055438035532342453157078830921424550229987147388055705727443388201436743517089042801308895599384318856927846073050843260302777975469243574166596432858074403454511357360564150073278314214922585398953480782481416712501168428230759536084146551825898512766026478003522111061746552703993274279233728291535193513610290393779999407060972854303912845254035824232077982542572024982248678871500716635371766793664203963920671788949560773696473075750709452823381118939421551681165074016392354218679547770288374553783506022670172914404304933863900049991075139366334249836717125220203610770176846167863468485226054065137263919077955751701654223024784456503265750071228708259489938310661388465840350049540044636837126749011735693840793671504082795880791581357559850038116495649366859385439120037458108164729893870239991716353342423695664680207951849329239481144888045489626812492412642361165454425585476694113013289559681258600103556810648496630596658902174848612800618799538751248703682164950306382336779853669355013887543299086035831017939978793340699274500208759080007886296783419471684414949359826783026852803371268116690246957012264210819386709954695495364479640168285236159213799914836319928817154101313020839136165412169440483792004204744649677697751492862090345529027307475490774182788340729706500352008761892743358797897398642860556172393239171787022530519317176459963446864047714533079416829164078636671644824632948791191916155647400929548992828962019302685569273996367003521539603635568562398377955486337940243164612664917435106791786221373938993826226383611805344052244344301783961780396610553412579771237441235087839815483787190199019911576782496122846084679767854468790874131269052366886446196461098564343021821304894181024638299419421300709026361846352338645184558819424269447934562615684837852131915898463987872896433735258868968593211581040355165235496202887912342976483904732513423381679340336028981953707361757589891041417788008039627613214876290170374523654247775637621219927813957520805381251093213313852375194105962382548684053171216301336884876946816614491868474324308418854238782040287207968439454513768386430149900613873555014339519057260463273039213043336160309957881)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2652194293902247400523280409708697705088660170678916782669777584843112451064381901900664850265602583837634657409538460674061076925364746427627,1101545116403596909764771339480927924001626954376846718,64551321932034152465048713403880,37691523780495801532795102002208863416327660,2652194257668997805005135783395973964979109586818786344746536022062221853166701113810508828193948151594830896419473253277107643381599564832248,307072032952570814113705351774661451258,1159802615799577054272296823549498154032635,1037242584830841655417213586576264305519227826402753857093002165289527941270831996099705363321706325253496563834367]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 820039652671678089266362634225773454865651241210770999597636274290474804580004305694962633448155379291882658335186779394308445742208940198695366932528416074104885001109991261768771983156184799314292110733141158494312857640589127188842482767262489157219596358470379578678424108104807858655231184982881141615824303171249541557023436504219127264636843879857829173940235223535529890173056835482980413743818596458296305596784196699884770145916423766286514739163949635310839173958969724698077380429586026064339348852602488941021559556013235054317656307089267256876724233319130758846149992457283536388722678837914206242911218584940607136616129935479361012110295926991421027276513345926863726514098457475152812285399704659743287363435747880433372352771288741541545858065792421632541112192957873600259569313869248321892796286739992347005951143337031373429921330974865678751573478482529760025091534766178738393804232817148966152625997037816962334367172254538991066326819273754234523440506159748004213279759317469179392933961552197057065347386062049038580885139591780547050521778291306503828986438347031282933789888512291959029279180917160533453945098114742788904304850360413407003268751994750915571410300757351206813676951908753002634855307124359884192683056717586017799093111035868857433740678286336294589527359986266225510612584501829610417803042491829504092566864448412456294162152162260581827797355986858857071997688504880605199757636459496327288389919182744607094299836143724076150738380049474207304254247646635066032266438437873038214128760563606584316626404615510511109017568760224232846272699761352777536358922933614904101096091947126046299566677825728933372005175808956723301860121756454415047801794809765671821974029529287260931698105183542016685086711960287089862973026256509422759387666869077803377611382653328661298726716001869989011599646270050727953544784891457152335191150697250315631546660690540193868878833556638130367538115465892104213673713965370830344444206379044361832040817744632125352383480021683888697464220796895191341805207766585381006427794163278486991652021508139694552932243102826971139456388130709210492822568003042156266384789486874215652730380788802127091796176530476799103435964098757733593601392975745853810162319708650581032346429300258261230835392662562323488780345831444268341823032839935035207933366958749482138608346596536161005629861277044423544493668840793335111668476188620518028248537024509151498171849292913716579148268579981665219117697839515551168932037397361502654534757325750861494421403432335809963626538445013050862732228420109435384595185835715938487535409918285596854800050453316677977038790619936848274140066376711917619758581141280970623506992104611230717986011776873026602)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [80390663881311664796666471794736194827880965709494,14686197878267918539238226717286126,300704261048978607190653374322937649750687719171,578199712603116866558250497722916641,1040427758363169056527750054052181126340395727384036055932759107538786555804609674815700496223368648700086857080759,8615837084598515163938791352,36961719273163939066207462429115052703457210,1057562725047086943324534892387951698124210877201493143753308498883428413989446169263611864576431747779326101266367,128656660600579386656066485618993846970924789730620842302255968971917709008776205451414558575068965440111878121,4626100989410661734530174502492144448571144156638707205944597840844800011176174386822101778289381116557998816661154829302340100081,68470278517257658608632437643745076678918928646103927620382991890384453154015709548986364622239383211532894165951666298866,570896480361783624690214555511234549,528804518406159715863413404949651446,4605853702847335743976339730907332647339886311641749819055213790993630749487377829461330010165135610151542782,2931567749430542671314674819071]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 89550897569456844099356110061893470351486620170112137722024473623406108193296710066000089760477653792252983093469425776467935839688747957694639438557712076120519307765938578292016258656128193934740626227207970996749738533755900618464435593421738402916854882064042729149410437276844890299285347054911686603459674511436318401647553204009397845580881432616113221932038221435129552402936657967508168852957015514568366032310037818854837064658979474481435164402184893236788322331795997062268474116000061846132669271980791906492596033207306474103339625621312458675676468758607295224690232024610301866171093545352444064366176011825423542592417136385003958232033315527812743831986187067569468541409496624452800593602307747025113374996533730966346178631786414125842391308681443754932593230334812250100774268059843884854308802240611160425937091883447039300298176664375238456032210808777144759037279873183925926440667448295022165469240350120988102002250895650196980446258578132220993252665474537329333223088141324132700167958648386100501410982191162429620744818561842692972081379295721693395192917970011569124656705630209089995064917483909585033627580599683238959801666909523115462548974679865340959992743427533647499873804816439304055448536525069385880777576004779992159382992589372692274324523209387706989491929195514837068335748728459275719014454936021451899728200434871634701550043983344024493842643812489313091644145220358193117066175090462545904562987253859492043904340934504399068138775441162261221345175205888354201079645491957280604901388035116359773660256008723866497267010610821052350085973277821522681601811543109853488944455294416061986579457000882436785645903191277258068265285030464484866728588964290182055384667242230184650397944541326247132186149096258626486956647006009557785995141803251700540808756557105894805442793570151414432178909166740308442687534977066137874534232115113388547786727334038197395360651955101254761680108869418155606289882719365345317891970866067465919588907318835566196844444339576062478405228939293690524305099123156960665707960042193570828021389195254506066773880131924487867013559444509249471948992905435126645518776532808358981457786907515220227135053358437103927381561235215033551363891433055401981650039547946290156885906915573305626219938268070074236168206492335823509891865520046061836812475351026154179125655852870015772487047260998272849648551710052379317103824374042335674311113982369805767965721361883536132089520081176241244056762356648113625232482539853317428508919842780732769574025211489664472811649197153389671422613309089766139265891691696622635665460463153368278279800950576983196552082046579335798696489565241443412753686156814110515784921496279273022336815143719012370530487256328159182583000688881312809176389466662283770165434800419089429539766044827809593232874915296803260090706702622646967260978476876094616619309198869316)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [562238000335140745876676127977940000680098236944385072185437668883351716561657918797819803354927143690685]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 446 s8 8192 (Replay.Compact.unpack 446 8192 13331908750257788280970782456018855190876137220646630801052391858049329746037467127341140984532686556268980299276694239253006673190962091471918580298740573298860222289324509589218775346487007229786461563973784341544460841410056672258151659696839787578225105884657014594336519365975123893113887606994873790706068748163492647671882384837602480431016325326859238612617977215293324790310856571205799448499256327456381788708109417461734949990006129179841003016375879310986865077699340693846175715926021406835558374468139781961076411377005542594367917793468881525276546271805538645754129520587400557421737249391652231008980226994449774010750305687132523143850974738280408806151051103143768503395706533475593726966892573371397781327486617130503921316958690936621073335573415087393762673937909808897591652061480369188769457231824636578256437964634022139513679375913471030059890811306090517043558807196656474759160467526009853480988143491147402761765030137702714910217368128538018926352112670085979971482179655845545110468816459390335416578068844818241562434633299149358626328209254512256998953264488818499761897651654483233600943990499103650423508872261404479413238016884904275851506366182797847111834266553851055115178830372602390764286775222735256511624271303651207519197845973590455724185073317381629410455345543221350860433174962936741095339504562321579463548742503381932389391372960216600904239434418658141904229307277228916772386066381035669080878399309996551560742331173877693217378063013684697357184525747441250514673847995649857260924537379448045551337743790694662960155878914051682072440864809773326253854781003126017456260633666160140385376817639531784627108800244379364749153789865310289615502650886327319175160652907183706943450822651470298140986279494550183185225810768025030901016909714400530411238307168693645104076952910233586078328749782412988293789522734991251030261561966727929915555175407872143873635919390908172149783247308505191900084933945562493351367956963356406307579216801429241513565107099551233808732378949437136169962912045555583924489141657116836185741967899474757428731180226150391889736072526783045952072097183223420917489536320330015244386161748505590908590692859584962910986719502932570796874946587411059945710364516507165200692066014765060794633597641142513719108522069568886913551913765709853241447469018111753966610228130667795654632633372362341831433875600302432776201875001849289462963990369108383943827920869119205812121442415878844550415973993862163318822827801869155809376981217668184772839093366395911570447987928969805734)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203544636947913250246869717915655403062503677386670735944 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))) 8637
  rw [show get s9 8637 = 3618503004345730155203544636947913250246869717915655403062503677386670735944 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203544636947913250246869717915655403062503677386670735944)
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
    (b32 : f 32 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203544636947913250246869717915655403062503677386670735944 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203544636947913250246869717915655403062503677386670735944 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=32 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=65 ∨ z.val=97 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b15,b16,b22,b23,b26,b29,b32,b48,b49,b51,b61,b64,b65,b76,b77,b86,b87,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b15 b16 b22 b23 b26 b29 b32 b48 b49 b51 b61 b64 b65 b76 b77 b86 b87 b90 b102 b113 b125
