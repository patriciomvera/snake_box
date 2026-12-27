import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53332555800657)) (.fork (leaf 54483429) (leaf 140203773255855))) (.fork (.fork (leaf 4325755) (leaf 103915459813421)) (.fork (leaf 48185458718) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (leaf 4227437) (leaf 69825498701911)) (.fork (leaf 57465681) (leaf 851768033450220264447797690392))) (.fork (.fork (leaf 4473257) (leaf 132505178546321)) (leaf 463241732871)))) (.fork (.fork (.fork (.fork (leaf 671) (leaf 65426781003799)) (.fork (leaf 56154801) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4424129) (leaf 119311441764505)) (.fork (leaf 444985893593) (leaf 2431034422976244434814670925645829369170640906)))) (.fork (.fork (.fork (leaf 4268551) (leaf 96211495673899)) (.fork (leaf 58384767) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4522493) (leaf 138001528610971)) (leaf 22541129293829))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 57729796874249)) (.fork (leaf 55220799) (leaf 141304224751809))) (.fork (.fork (leaf 4407735) (leaf 109411541508227)) (.fork (leaf 53823291506) (leaf 1228109365533442170262822191216)))) (.fork (.fork (.fork (leaf 4260111) (leaf 85218258296859)) (.fork (leaf 58384657) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 4489713) (leaf 136901614280857)) (leaf 473577759523)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 66528440279095)) (.fork (leaf 56744697) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4440547) (leaf 125908377215173)) (leaf 455858856691))) (.fork (.fork (.fork (leaf 4292977) (leaf 99509627953203)) (.fork (leaf 43085619283) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 5021876) (leaf 138005287166179)) (leaf 53328528777233))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 53332690051153)) (.fork (leaf 54843921) (leaf 140204578889951))) (.fork (.fork (leaf 4358513) (leaf 106113677910169)) (.fork (leaf 51272843340) (leaf 1178586625400023222798062420060)))) (.fork (.fork (.fork (leaf 4243787) (leaf 72018749857795)) (.fork (leaf 57990033) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 4489617) (leaf 132507191861423)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 66526963769417)) (.fork (leaf 56515293) (leaf 772530199529286403885239697432))) (.fork (.fork (leaf 4432411) (leaf 122609976598687)) (leaf 452637237995))) (.fork (.fork (.fork (leaf 4276583) (leaf 96218610196615)) (.fork (leaf 41206341687) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4555249) (leaf 138004481728715)) (leaf 40134925950981))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 62128917192777)) (.fork (leaf 55794309) (leaf 668530540958528860065840054278))) (.fork (.fork (leaf 4407799) (leaf 118211393151111)) (.fork (leaf 440556167885) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (leaf 4260169) (leaf 95118829920301)) (.fork (leaf 58384719) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 4506085) (leaf 136905641074869)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 68725987057741)) (.fork (leaf 57088803) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 4456905) (leaf 130303739076653)) (leaf 460154348287))) (.fork (.fork (.fork (leaf 4309323) (leaf 100615582834823)) (.fork (leaf 44964896879) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 53762445) (leaf 139105066770555)) (leaf 53332287299657))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 53332690018337)) (.fork (leaf 54663675) (leaf 140204578398331))) (.fork (.fork (leaf 4342033) (leaf 105015105871919)) (.fork (leaf 50064736314) (leaf 1163737993836125587323841855574)))) (.fork (.fork (.fork (leaf 4235779) (leaf 69827109511271)) (.fork (leaf 57662313) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 4473315) (leaf 132506789224649)) (leaf 464852542219)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 65427989127267)) (.fork (leaf 56335047) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 4424165) (leaf 120409073868827)) (leaf 451026428647))) (.fork (.fork (.fork (leaf 4276535) (leaf 96214716899371)) (.fork (leaf 38655893521) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 4538777) (leaf 138003676356763)) (leaf 31339772813353))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 59929625501773)) (.fork (leaf 55417431) (leaf 141304358969585))) (.fork (.fork (leaf 4407767) (leaf 114912858284177)) (.fork (leaf 435857973953) (leaf 1228113899115955198964373258352)))) (.fork (.fork (.fork (leaf 4260137) (leaf 95115071037483)) (.fork (leaf 58384687) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4506025) (leaf 136904835899561)) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 67626206978075)) (.fork (leaf 56908557) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 4456849) (leaf 128108474425541)) (leaf 458543538941))) (.fork (.fork (.fork (leaf 4309257) (leaf 99516876496949)) (.fork (leaf 43756789853) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 53188935) (leaf 139104664330421)) (leaf 53331750412305))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 56630151028807)) (.fork (leaf 55024167) (leaf 141303956185305))) (.fork (.fork (leaf 4407707) (leaf 106115691307167)) (.fork (leaf 52212482138) (leaf 1183547452611514839356069757022)))) (.fork (.fork (.fork (leaf 4243821) (leaf 83022725570691)) (.fork (leaf 58186665) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4489665) (leaf 134702322327605)) (leaf 470893077275)))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 66527500754985)) (.fork (leaf 56679153) (leaf 817101480593356629586108497930))) (.fork (.fork (leaf 4440517) (leaf 124801482793059)) (leaf 454248047345))) (.fork (.fork (.fork (leaf 4292897) (leaf 97318390046765)) (.fork (leaf 42548682827) (leaf 1084509830362490931464203714710))) (.fork (.fork (leaf 4972718) (leaf 138005018534011)) (leaf 44532435656713))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 62129454243913)) (.fork (leaf 55974555) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4424089) (leaf 119311307415701)) (.fork (leaf 443375084243) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4260193) (leaf 96210421899279)) (.fork (leaf 58384743) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 4522433) (leaf 137997233135739)) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 68727329169461)) (.fork (leaf 57269049) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 4456961) (leaf 131403384971311)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 4325661) (leaf 101716973658265)) (.fork (leaf 46843117578) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 54303183) (leaf 140200551768223)) (leaf 53332555702301))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 53332689952847)) (.fork (leaf 54516201) (leaf 140204444672215))) (.fork (.fork (leaf 4325759) (leaf 105014166282395)) (.fork (leaf 48856629288) (leaf 1158785629363652716749034520660)))) (.fork (.fork (.fork (leaf 4227445) (leaf 69826975162423)) (.fork (leaf 57629541) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 4473289) (leaf 132505178595529)) (leaf 464584073995)))) (.fork (.fork (.fork (.fork (leaf 679) (leaf 65427854876711)) (.fork (leaf 56187573) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 4424149) (leaf 120406925860891)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 4276521) (leaf 96214716899343)) (.fork (leaf 38118957065) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 4530727) (leaf 138003407855771)) (leaf 26941189365801))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 57731273482279)) (.fork (leaf 55253571) (leaf 141304358904001))) (.fork (.fork (leaf 4407759) (leaf 113811198697607)) (.fork (leaf 54494462076) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 4260119) (leaf 88521357598865)) (.fork (leaf 58384681) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4505997) (leaf 136903762026649)) (leaf 473846227747)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 67626072629275)) (.fork (leaf 56875785) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 4440573) (leaf 128107668971721)) (leaf 457201197817))) (.fork (.fork (.fork (leaf 4292991) (leaf 99513654517813)) (.fork (leaf 43354087511) (leaf 1119166711812874212685653246020))) (.fork (.fork (leaf 5218508) (leaf 139104127590573)) (leaf 53331750395921))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 56628003282983)) (.fork (leaf 54876693) (leaf 140204713140347))) (.fork (.fork (leaf 4366867) (leaf 106115288703129)) (.fork (leaf 51809779796) (leaf 1183547452611514839355532492894)))) (.fork (.fork (.fork (leaf 4243795) (leaf 76425118900227)) (.fork (leaf 58022805) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4489631) (leaf 133606435217507)) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 66526963769431)) (.fork (leaf 56548065) (leaf 807196750615330164414538596358))) (.fork (.fork (leaf 4440493) (leaf 124801482776611)) (leaf 453979579121))) (.fork (.fork (.fork (leaf 4292881) (leaf 96218744414255)) (.fork (leaf 42280214599) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 4555259) (leaf 138004750229731)) (leaf 44531361882121))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 62128917192783)) (.fork (leaf 55827081) (leaf 688339998553290462583100424198))) (.fork (.fork (leaf 4424077) (leaf 119310502125765)) (.fork (leaf 442032743119) (leaf 1247920940039705221736103870584)))) (.fork (.fork (.fork (leaf 4260183) (leaf 95119232573485)) (.fork (leaf 58384727) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 4522393) (leaf 137997098901595)) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 68726792233005)) (.fork (leaf 57236277) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 4456945) (leaf 130304812884013)) (leaf 461496689413))) (.fork (.fork (.fork (leaf 4309361) (leaf 101716972740661)) (.fork (leaf 45501833335) (leaf 1143928535577245169356555534414))) (.fork (.fork (leaf 53942691) (leaf 139105067163771)) (leaf 53332287348809))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 42 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 53332690018391)) (.fork (leaf 54696447) (leaf 140204578791547))) (.fork (.fork (leaf 4342093) (leaf 105015642808479)) (.fork (leaf 50601672770) (leaf 1163737994057491022557568221270)))) (.fork (.fork (.fork (leaf 4243741) (leaf 69827243663455)) (.fork (leaf 57826173) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4473337) (leaf 132506789388489)) (leaf 467537224469)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 66524279119913)) (.fork (leaf 56367819) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4424185) (leaf 122608365592731)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 4276563) (leaf 96216999387271)) (.fork (leaf 39729766433) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 4538825) (leaf 138004481663099)) (leaf 37933755179011))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 62125695688749)) (.fork (leaf 55450203) (leaf 141304358985975))) (.fork (.fork (leaf 4407779) (leaf 118207768879239)) (.fork (leaf 437468783299) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (leaf 4260153) (leaf 95115071168557)) (.fork (leaf 58384713) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 4506063) (leaf 136905372803273)) (leaf 475457037097)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 68723570810925)) (.fork (leaf 57056031) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 4456873) (leaf 130303738617901)) (leaf 458812007165))) (.fork (.fork (.fork (leaf 4309265) (leaf 99517815234611)) (.fork (leaf 44025258081) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 53582199) (leaf 139104933028021)) (leaf 53331750412365))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 56630687948871)) (.fork (leaf 55056939) (leaf 141303956283609))) (.fork (.fork (leaf 4407727) (leaf 107211444477955)) (.fork (leaf 53286355050) (leaf 1198399711211152762293703704676)))) (.fork (.fork (.fork (leaf 4243837) (leaf 85218258280459)) (.fork (leaf 58219437) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 4489679) (leaf 134705544077493)) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 66528037642343)) (.fork (leaf 56711925) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 4440533) (leaf 124802288115811)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4292945) (leaf 97318524526737)) (.fork (leaf 42817151055) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 5014111) (leaf 138005018599635)) (leaf 44535120453641))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 62129856897071)) (.fork (leaf 56007327) (leaf 713101822022495500225963294736))) (.fork (.fork (leaf 4424109) (leaf 119311441272983)) (.fork (leaf 443643552467) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4260217) (leaf 96211495673871)) (.fork (leaf 58384761) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 4522457) (leaf 138001260109979)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 69823216672815)) (.fork (leaf 57432909) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 4473223) (leaf 132503030833297)) (leaf 462973264647))) (.fork (.fork (.fork (leaf 4325721) (leaf 101717107974297)) (.fork (leaf 47380054034) (leaf 1148880900271092483464258715728))) (.fork (.fork (leaf 54335955) (leaf 140202699514015)) (leaf 53332555767837))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 53332555800661)) (.fork (leaf 54499815) (leaf 140203907735727))) (.fork (.fork (leaf 4325757) (leaf 103915996749877)) (.fork (leaf 48453926946) (leaf 1158785629363652716748094996564)))) (.fork (.fork (.fork (leaf 4227441) (leaf 69826438291503)) (.fork (leaf 57613155) (leaf 866625127531762202371785605150))) (.fork (.fork (leaf 4473267) (leaf 132505178595473)) (leaf 464449839883)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 65427854778423)) (.fork (leaf 56171187) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 4424133) (leaf 119311441764553)) (.fork (leaf 445120127705) (leaf 2832537685053138941085243776625896084418019386)))) (.fork (.fork (.fork (leaf 4276489) (leaf 96211495690287)) (.fork (leaf 58399683) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4522497) (leaf 138003407790235)) (leaf 26941189365777))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 57730333745161)) (.fork (leaf 55237185) (leaf 141304224751857))) (.fork (.fork (leaf 4407755) (leaf 109412615250051)) (.fork (leaf 54225993848) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 4260113) (leaf 87421443301511)) (.fork (leaf 58384669) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4497955) (leaf 136903761928345)) (leaf 473711993635)))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 66528440279127)) (.fork (leaf 56859399) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 4440549) (leaf 127008827564131)) (leaf 457066963705))) (.fork (.fork (.fork (leaf 4292987) (leaf 99513654485043)) (.fork (leaf 43219853397) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 5218380) (leaf 139100905971885)) (leaf 53331750035473))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 53332690051161)) (.fork (leaf 54860307) (leaf 140204578889967))) (.fork (.fork (leaf 4358523) (leaf 106114751783085)) (.fork (leaf 51407077454) (leaf 1178595087991454503741959667804)))) (.fork (.fork (.fork (leaf 4243789) (leaf 72019286728707)) (.fork (leaf 58006419) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4489627) (leaf 133606032564323)) (leaf 470490374939)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 66526963769429)) (.fork (leaf 56531679) (leaf 787387293610801321311109300254))) (.fork (.fork (leaf 4440461) (leaf 123709622493337)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4292879) (leaf 96218744217647)) (.fork (leaf 41743278143) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4555257) (leaf 138004616012003)) (leaf 43433863553039))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 62128917192781)) (.fork (leaf 55810695) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 4407803) (leaf 119307280507029)) (.fork (leaf 441898509007) (leaf 1247920940039696207939779362936)))) (.fork (.fork (.fork (leaf 4260175) (leaf 95119231787051)) (.fork (leaf 58384725) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 4506097) (leaf 136905641205941)) (leaf 476933612333)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 68725987057749)) (.fork (leaf 57105189) (leaf 841863304062557165278745624596))) (.fork (.fork (leaf 4456911) (leaf 130304007577645)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4309325) (leaf 100617059360903)) (.fork (leaf 45099130993) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 53926305) (leaf 139105067032699)) (leaf 53332287332425))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 53332690018385)) (.fork (leaf 54680061) (leaf 140204578660475))) (.fork (.fork (leaf 4342043) (leaf 105015105904687)) (.fork (leaf 50467438656) (leaf 1163737994057491022556762914902)))) (.fork (.fork (.fork (leaf 4243739) (leaf 69827243532351)) (.fork (leaf 57809787) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 4473317) (leaf 132506789388457)) (leaf 467402990357)))) (.fork (.fork (.fork (.fork (leaf 1105924) (leaf 65428391780451)) (.fork (leaf 56351433) (leaf 767577834835439090877182820374))) (.fork (.fork (leaf 4424177) (leaf 122606352326811)) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4276551) (leaf 96214716915759)) (.fork (leaf 39058595863) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4538779) (leaf 138004481400955)) (leaf 33538661785629))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 61029808201775)) (.fork (leaf 55433817) (leaf 141304358985951))) (.fork (.fork (leaf 4407775) (leaf 117110136316053)) (.fork (leaf 437334549187) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (leaf 4260143) (leaf 95115071070253)) (.fork (leaf 58384695) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4506057) (leaf 136904835899593)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 67626341195803)) (.fork (leaf 56924943) (leaf 831958574674831012416107118608))) (.fork (.fork (leaf 4456857) (leaf 129207986053219)) (leaf 458677773053))) (.fork (.fork (.fork (leaf 4309263) (leaf 99517413531813)) (.fork (leaf 43891023967) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 53565813) (leaf 139104664461493)) (leaf 53331750412361))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 56630687899719)) (.fork (leaf 55040553) (leaf 141303956250817))) (.fork (.fork (leaf 4407711) (leaf 106115691372719)) (.fork (leaf 52883652708) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4243835) (leaf 84122371432583)) (.fork (leaf 58203051) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 4489675) (leaf 134702591025205)) (leaf 472101184289)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 66527500755017)) (.fork (leaf 56695539) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4440523) (leaf 124801751244899)) (leaf 455456154355))) (.fork (.fork (.fork (leaf 4292939) (leaf 97318524280879)) (.fork (leaf 42686259806) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 5014110) (leaf 138005018599603)) (leaf 44535120011273))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 62129722466349)) (.fork (leaf 55990941) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4424105) (leaf 119311307448473)) (.fork (leaf 443509318355) (leaf 1252872095844639916863203786938)))) (.fork (.fork (.fork (leaf 4260209) (leaf 96210556149775)) (.fork (leaf 58384753) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 4522453) (leaf 138001260044443)) (leaf 11545476112387)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 68727597867061)) (.fork (leaf 57285435) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 4465183) (leaf 131404458745903)) (leaf 461899391749))) (.fork (.fork (.fork (leaf 4325665) (leaf 101716973740085)) (.fork (leaf 47245819920) (leaf 1143928535577249675705230868622))) (.fork (.fork (leaf 54319569) (leaf 140200686117039)) (leaf 53332555735117))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 20 41 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 53332690001999)) (.fork (leaf 54532587) (leaf 140204577906811))) (.fork (.fork (leaf 4334095) (leaf 105015105675311)) (.fork (leaf 49796268086) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 4227449) (leaf 69826975162455)) (.fork (leaf 57645927) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 4473303) (leaf 132506789159081)) (leaf 464718308107)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 65427854876743)) (.fork (leaf 56318661) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 4424157) (leaf 120407194820635)) (leaf 450892194535))) (.fork (.fork (.fork (leaf 4276531) (leaf 96214716899367)) (.fork (leaf 38521659407) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 4538769) (leaf 138003542139035)) (leaf 29140078338053))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 57731273482311)) (.fork (leaf 55401045) (leaf 141304358969537))) (.fork (.fork (leaf 4407763) (leaf 113812943986823)) (.fork (leaf 54628696190) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 4260129) (leaf 89619258433539)) (.fork (leaf 58384685) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4506001) (leaf 136903762043033)) (leaf 473980461859)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 67626072694811)) (.fork (leaf 56892171) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4456839) (leaf 128108474212521)) (leaf 457335431929))) (.fork (.fork (.fork (leaf 4301323) (leaf 99513654550581)) (.fork (leaf 43488321625) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 53002939) (leaf 139104396091565)) (leaf 53331750395977))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 56628540203047)) (.fork (leaf 54893079) (leaf 141303419314385))) (.fork (.fork (leaf 4407687) (leaf 106115557138605)) (.fork (leaf 51944013910) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (leaf 4243797) (leaf 80823165411331)) (.fork (leaf 58039191) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4489645) (leaf 134702322065461)) (leaf 470758843163)))) (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 66527500640329)) (.fork (leaf 56564451) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4440501) (leaf 124801482776643)) (leaf 454113813233))) (.fork (.fork (.fork (leaf 4292891) (leaf 97318389293101)) (.fork (leaf 42414448713) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 4563499) (leaf 138005018271867)) (leaf 44531361898505))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 62129454243881)) (.fork (leaf 55958169) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 4424081) (leaf 119311039013061)) (.fork (leaf 442166977231) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 4260191) (leaf 96210421866511)) (.fork (leaf 58384737) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4522399) (leaf 137997233119323)) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 68727060930605)) (.fork (leaf 57252663) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 4456953) (leaf 131403384938543)) (leaf 461630923525))) (.fork (.fork (.fork (leaf 4325659) (leaf 101716973494325)) (.fork (leaf 45636067449) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 53959077) (leaf 139105067229307)) (leaf 53332287348821))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 53332690051105)) (.fork (leaf 54712833) (leaf 140204578857083))) (.fork (.fork (leaf 4358445) (leaf 106113677861009)) (.fork (leaf 51004375112) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (leaf 4243757) (leaf 69827243728991)) (.fork (leaf 57842559) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4489613) (leaf 132507057823917)) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 66524279136309)) (.fork (leaf 56498907) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 4424189) (leaf 122609573945543)) (leaf 452503003883))) (.fork (.fork (.fork (leaf 4276569) (leaf 96217938911367)) (.fork (leaf 40266702889) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 4555177) (leaf 138004481728683)) (leaf 40133315338245))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 62128917192721)) (.fork (leaf 55777923) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 4407791) (leaf 118210990497927)) (.fork (leaf 440421933773) (leaf 1242968575382764907675556167798)))) (.fork (.fork (.fork (leaf 4260159) (leaf 95117218521101)) (.fork (leaf 58384717) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 4506065) (leaf 136905372803301)) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 68725987057693)) (.fork (leaf 57072417) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4456897) (leaf 130303738880045)) (leaf 460020114175))) (.fork (.fork (.fork (leaf 4309293) (leaf 99517816021045)) (.fork (leaf 44562194537) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 53746059) (leaf 139105066262651)) (leaf 53332287299617))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 56631493189671)) (.fork (leaf 55073325) (leaf 141304224686273))) (.fork (.fork (leaf 4407731) (leaf 109411004637315)) (.fork (leaf 53689057392) (leaf 1223161534459014884902752075886)))) (.fork (.fork (.fork (leaf 4260105) (leaf 85218258280467)) (.fork (leaf 58383297) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 4489695) (leaf 135804653068487)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 66528305913909)) (.fork (leaf 56728311) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 4440541) (leaf 125906229502117)) (leaf 455724622579))) (.fork (.fork (.fork (leaf 4292961) (leaf 97318524526761)) (.fork (leaf 42951385169) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 5021748) (leaf 138005152948451)) (leaf 51129505521691))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 65426780774423)) (.fork (leaf 56138415) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4424117) (leaf 119311441666201)) (.fork (leaf 443777786579) (leaf 1267728283084202655529647472768)))) (.fork (.fork (.fork (leaf 4260223) (leaf 96211495673895)) (.fork (leaf 58384765) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4522489) (leaf 138001394393243)) (leaf 18143082831881)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 69825498701903)) (.fork (leaf 57449295) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4473241) (leaf 132503030849709)) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4325729) (leaf 102815008776219)) (.fork (leaf 48051224604) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 54352341) (leaf 140202699579551)) (leaf 53332555767885))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53332555800657)) (.fork (leaf 54483429) (leaf 140203773255855))) (.fork (.fork (leaf 4325755) (leaf 103915459813421)) (.fork (leaf 48185458718) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (leaf 4227437) (leaf 69825498701911)) (.fork (leaf 57465681) (leaf 851768033450220264447797690392))) (.fork (.fork (leaf 4473257) (leaf 132505178546321)) (leaf 463241732871)))) (.fork (.fork (.fork (.fork (leaf 671) (leaf 65426781003799)) (.fork (leaf 56154801) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4424129) (leaf 119311441764505)) (.fork (leaf 444985893593) (leaf 2431034422976244434814670925645829369170640906)))) (.fork (.fork (.fork (leaf 4268551) (leaf 96211495673899)) (.fork (leaf 58384767) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4522493) (leaf 138001528610971)) (leaf 22541129293829))))) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 57729796874249)) (.fork (leaf 55220799) (leaf 141304224751809))) (.fork (.fork (leaf 4407735) (leaf 109411541508227)) (.fork (leaf 53823291506) (leaf 1228109365533442170262822191216)))) (.fork (.fork (.fork (leaf 4260111) (leaf 85218258296859)) (.fork (leaf 58384657) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 4489713) (leaf 136901614280857)) (leaf 473577759523)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 66528440279095)) (.fork (leaf 56744697) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4440547) (leaf 125908377215173)) (leaf 455858856691))) (.fork (.fork (.fork (leaf 4292977) (leaf 99509627953203)) (.fork (leaf 43085619283) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 5021876) (leaf 138005287166179)) (leaf 53328528777233)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 53332690051153)) (.fork (leaf 54843921) (leaf 140204578889951))) (.fork (.fork (leaf 4358513) (leaf 106113677910169)) (.fork (leaf 51272843340) (leaf 1178586625400023222798062420060)))) (.fork (.fork (.fork (leaf 4243787) (leaf 72018749857795)) (.fork (leaf 57990033) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 4489617) (leaf 132507191861423)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 66526963769417)) (.fork (leaf 56515293) (leaf 772530199529286403885239697432))) (.fork (.fork (leaf 4432411) (leaf 122609976598687)) (leaf 452637237995))) (.fork (.fork (.fork (leaf 4276583) (leaf 96218610196615)) (.fork (leaf 41206341687) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4555249) (leaf 138004481728715)) (leaf 40134925950981))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 62128917192777)) (.fork (leaf 55794309) (leaf 668530540958528860065840054278))) (.fork (.fork (leaf 4407799) (leaf 118211393151111)) (.fork (leaf 440556167885) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (leaf 4260169) (leaf 95118829920301)) (.fork (leaf 58384719) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 4506085) (leaf 136905641074869)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 68725987057741)) (.fork (leaf 57088803) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 4456905) (leaf 130303739076653)) (leaf 460154348287))) (.fork (.fork (.fork (leaf 4309323) (leaf 100615582834823)) (.fork (leaf 44964896879) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 53762445) (leaf 139105066770555)) (leaf 53332287299657))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 53332690018337)) (.fork (leaf 54663675) (leaf 140204578398331))) (.fork (.fork (leaf 4342033) (leaf 105015105871919)) (.fork (leaf 50064736314) (leaf 1163737993836125587323841855574)))) (.fork (.fork (.fork (leaf 4235779) (leaf 69827109511271)) (.fork (leaf 57662313) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 4473315) (leaf 132506789224649)) (leaf 464852542219)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 65427989127267)) (.fork (leaf 56335047) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 4424165) (leaf 120409073868827)) (leaf 451026428647))) (.fork (.fork (.fork (leaf 4276535) (leaf 96214716899371)) (.fork (leaf 38655893521) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 4538777) (leaf 138003676356763)) (leaf 31339772813353))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 59929625501773)) (.fork (leaf 55417431) (leaf 141304358969585))) (.fork (.fork (leaf 4407767) (leaf 114912858284177)) (.fork (leaf 435857973953) (leaf 1228113899115955198964373258352)))) (.fork (.fork (.fork (leaf 4260137) (leaf 95115071037483)) (.fork (leaf 58384687) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4506025) (leaf 136904835899561)) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 67626206978075)) (.fork (leaf 56908557) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 4456849) (leaf 128108474425541)) (leaf 458543538941))) (.fork (.fork (.fork (leaf 4309257) (leaf 99516876496949)) (.fork (leaf 43756789853) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 53188935) (leaf 139104664330421)) (leaf 53331750412305)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 56630151028807)) (.fork (leaf 55024167) (leaf 141303956185305))) (.fork (.fork (leaf 4407707) (leaf 106115691307167)) (.fork (leaf 52212482138) (leaf 1183547452611514839356069757022)))) (.fork (.fork (.fork (leaf 4243821) (leaf 83022725570691)) (.fork (leaf 58186665) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4489665) (leaf 134702322327605)) (leaf 470893077275)))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 66527500754985)) (.fork (leaf 56679153) (leaf 817101480593356629586108497930))) (.fork (.fork (leaf 4440517) (leaf 124801482793059)) (leaf 454248047345))) (.fork (.fork (.fork (leaf 4292897) (leaf 97318390046765)) (.fork (leaf 42548682827) (leaf 1084509830362490931464203714710))) (.fork (.fork (leaf 4972718) (leaf 138005018534011)) (leaf 44532435656713))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 62129454243913)) (.fork (leaf 55974555) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4424089) (leaf 119311307415701)) (.fork (leaf 443375084243) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4260193) (leaf 96210421899279)) (.fork (leaf 58384743) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 4522433) (leaf 137997233135739)) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 68727329169461)) (.fork (leaf 57269049) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 4456961) (leaf 131403384971311)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 4325661) (leaf 101716973658265)) (.fork (leaf 46843117578) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 54303183) (leaf 140200551768223)) (leaf 53332555702301)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 53332689952847)) (.fork (leaf 54516201) (leaf 140204444672215))) (.fork (.fork (leaf 4325759) (leaf 105014166282395)) (.fork (leaf 48856629288) (leaf 1158785629363652716749034520660)))) (.fork (.fork (.fork (leaf 4227445) (leaf 69826975162423)) (.fork (leaf 57629541) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 4473289) (leaf 132505178595529)) (leaf 464584073995)))) (.fork (.fork (.fork (.fork (leaf 679) (leaf 65427854876711)) (.fork (leaf 56187573) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 4424149) (leaf 120406925860891)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 4276521) (leaf 96214716899343)) (.fork (leaf 38118957065) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 4530727) (leaf 138003407855771)) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 57731273482279)) (.fork (leaf 55253571) (leaf 141304358904001))) (.fork (.fork (leaf 4407759) (leaf 113811198697607)) (.fork (leaf 54494462076) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 4260119) (leaf 88521357598865)) (.fork (leaf 58384681) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4505997) (leaf 136903762026649)) (leaf 473846227747)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 67626072629275)) (.fork (leaf 56875785) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 4440573) (leaf 128107668971721)) (leaf 457201197817))) (.fork (.fork (.fork (leaf 4292991) (leaf 99513654517813)) (.fork (leaf 43354087511) (leaf 1119166711812874212685653246020))) (.fork (.fork (leaf 5218508) (leaf 139104127590573)) (leaf 53331750395921)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 56628003282983)) (.fork (leaf 54876693) (leaf 140204713140347))) (.fork (.fork (leaf 4366867) (leaf 106115288703129)) (.fork (leaf 51809779796) (leaf 1183547452611514839355532492894)))) (.fork (.fork (.fork (leaf 4243795) (leaf 76425118900227)) (.fork (leaf 58022805) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4489631) (leaf 133606435217507)) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 66526963769431)) (.fork (leaf 56548065) (leaf 807196750615330164414538596358))) (.fork (.fork (leaf 4440493) (leaf 124801482776611)) (leaf 453979579121))) (.fork (.fork (.fork (leaf 4292881) (leaf 96218744414255)) (.fork (leaf 42280214599) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 4555259) (leaf 138004750229731)) (leaf 44531361882121))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 62128917192783)) (.fork (leaf 55827081) (leaf 688339998553290462583100424198))) (.fork (.fork (leaf 4424077) (leaf 119310502125765)) (.fork (leaf 442032743119) (leaf 1247920940039705221736103870584)))) (.fork (.fork (.fork (leaf 4260183) (leaf 95119232573485)) (.fork (leaf 58384727) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 4522393) (leaf 137997098901595)) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 68726792233005)) (.fork (leaf 57236277) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 4456945) (leaf 130304812884013)) (leaf 461496689413))) (.fork (.fork (.fork (leaf 4309361) (leaf 101716972740661)) (.fork (leaf 45501833335) (leaf 1143928535577245169356555534414))) (.fork (.fork (leaf 53942691) (leaf 139105067163771)) (leaf 53332287348809))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 53332690018391)) (.fork (leaf 54696447) (leaf 140204578791547))) (.fork (.fork (leaf 4342093) (leaf 105015642808479)) (.fork (leaf 50601672770) (leaf 1163737994057491022557568221270)))) (.fork (.fork (.fork (leaf 4243741) (leaf 69827243663455)) (.fork (leaf 57826173) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4473337) (leaf 132506789388489)) (leaf 467537224469)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 66524279119913)) (.fork (leaf 56367819) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4424185) (leaf 122608365592731)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 4276563) (leaf 96216999387271)) (.fork (leaf 39729766433) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 4538825) (leaf 138004481663099)) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 62125695688749)) (.fork (leaf 55450203) (leaf 141304358985975))) (.fork (.fork (leaf 4407779) (leaf 118207768879239)) (.fork (leaf 437468783299) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (leaf 4260153) (leaf 95115071168557)) (.fork (leaf 58384713) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 4506063) (leaf 136905372803273)) (leaf 475457037097)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 68723570810925)) (.fork (leaf 57056031) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 4456873) (leaf 130303738617901)) (leaf 458812007165))) (.fork (.fork (.fork (leaf 4309265) (leaf 99517815234611)) (.fork (leaf 44025258081) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 53582199) (leaf 139104933028021)) (leaf 53331750412365)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 56630687948871)) (.fork (leaf 55056939) (leaf 141303956283609))) (.fork (.fork (leaf 4407727) (leaf 107211444477955)) (.fork (leaf 53286355050) (leaf 1198399711211152762293703704676)))) (.fork (.fork (.fork (leaf 4243837) (leaf 85218258280459)) (.fork (leaf 58219437) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 4489679) (leaf 134705544077493)) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 66528037642343)) (.fork (leaf 56711925) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 4440533) (leaf 124802288115811)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4292945) (leaf 97318524526737)) (.fork (leaf 42817151055) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 5014111) (leaf 138005018599635)) (leaf 44535120453641))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 62129856897071)) (.fork (leaf 56007327) (leaf 713101822022495500225963294736))) (.fork (.fork (leaf 4424109) (leaf 119311441272983)) (.fork (leaf 443643552467) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4260217) (leaf 96211495673871)) (.fork (leaf 58384761) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 4522457) (leaf 138001260109979)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 69823216672815)) (.fork (leaf 57432909) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 4473223) (leaf 132503030833297)) (leaf 462973264647))) (.fork (.fork (.fork (leaf 4325721) (leaf 101717107974297)) (.fork (leaf 47380054034) (leaf 1148880900271092483464258715728))) (.fork (.fork (leaf 54335955) (leaf 140202699514015)) (leaf 53332555767837))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 53332555800661)) (.fork (leaf 54499815) (leaf 140203907735727))) (.fork (.fork (leaf 4325757) (leaf 103915996749877)) (.fork (leaf 48453926946) (leaf 1158785629363652716748094996564)))) (.fork (.fork (.fork (leaf 4227441) (leaf 69826438291503)) (.fork (leaf 57613155) (leaf 866625127531762202371785605150))) (.fork (.fork (leaf 4473267) (leaf 132505178595473)) (leaf 464449839883)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 65427854778423)) (.fork (leaf 56171187) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 4424133) (leaf 119311441764553)) (.fork (leaf 445120127705) (leaf 2832537685053138941085243776625896084418019386)))) (.fork (.fork (.fork (leaf 4276489) (leaf 96211495690287)) (.fork (leaf 58399683) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4522497) (leaf 138003407790235)) (leaf 26941189365777))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 57730333745161)) (.fork (leaf 55237185) (leaf 141304224751857))) (.fork (.fork (leaf 4407755) (leaf 109412615250051)) (.fork (leaf 54225993848) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 4260113) (leaf 87421443301511)) (.fork (leaf 58384669) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4497955) (leaf 136903761928345)) (leaf 473711993635)))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 66528440279127)) (.fork (leaf 56859399) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 4440549) (leaf 127008827564131)) (leaf 457066963705))) (.fork (.fork (.fork (leaf 4292987) (leaf 99513654485043)) (.fork (leaf 43219853397) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 5218380) (leaf 139100905971885)) (leaf 53331750035473)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 53332690051161)) (.fork (leaf 54860307) (leaf 140204578889967))) (.fork (.fork (leaf 4358523) (leaf 106114751783085)) (.fork (leaf 51407077454) (leaf 1178595087991454503741959667804)))) (.fork (.fork (.fork (leaf 4243789) (leaf 72019286728707)) (.fork (leaf 58006419) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4489627) (leaf 133606032564323)) (leaf 470490374939)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 66526963769429)) (.fork (leaf 56531679) (leaf 787387293610801321311109300254))) (.fork (.fork (leaf 4440461) (leaf 123709622493337)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4292879) (leaf 96218744217647)) (.fork (leaf 41743278143) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4555257) (leaf 138004616012003)) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 62128917192781)) (.fork (leaf 55810695) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 4407803) (leaf 119307280507029)) (.fork (leaf 441898509007) (leaf 1247920940039696207939779362936)))) (.fork (.fork (.fork (leaf 4260175) (leaf 95119231787051)) (.fork (leaf 58384725) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 4506097) (leaf 136905641205941)) (leaf 476933612333)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 68725987057749)) (.fork (leaf 57105189) (leaf 841863304062557165278745624596))) (.fork (.fork (leaf 4456911) (leaf 130304007577645)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4309325) (leaf 100617059360903)) (.fork (leaf 45099130993) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 53926305) (leaf 139105067032699)) (leaf 53332287332425))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 53332690018385)) (.fork (leaf 54680061) (leaf 140204578660475))) (.fork (.fork (leaf 4342043) (leaf 105015105904687)) (.fork (leaf 50467438656) (leaf 1163737994057491022556762914902)))) (.fork (.fork (.fork (leaf 4243739) (leaf 69827243532351)) (.fork (leaf 57809787) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 4473317) (leaf 132506789388457)) (leaf 467402990357)))) (.fork (.fork (.fork (.fork (leaf 1105924) (leaf 65428391780451)) (.fork (leaf 56351433) (leaf 767577834835439090877182820374))) (.fork (.fork (leaf 4424177) (leaf 122606352326811)) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4276551) (leaf 96214716915759)) (.fork (leaf 39058595863) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4538779) (leaf 138004481400955)) (leaf 33538661785629))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 61029808201775)) (.fork (leaf 55433817) (leaf 141304358985951))) (.fork (.fork (leaf 4407775) (leaf 117110136316053)) (.fork (leaf 437334549187) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (leaf 4260143) (leaf 95115071070253)) (.fork (leaf 58384695) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4506057) (leaf 136904835899593)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 67626341195803)) (.fork (leaf 56924943) (leaf 831958574674831012416107118608))) (.fork (.fork (leaf 4456857) (leaf 129207986053219)) (leaf 458677773053))) (.fork (.fork (.fork (leaf 4309263) (leaf 99517413531813)) (.fork (leaf 43891023967) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 53565813) (leaf 139104664461493)) (leaf 53331750412361)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 56630687899719)) (.fork (leaf 55040553) (leaf 141303956250817))) (.fork (.fork (leaf 4407711) (leaf 106115691372719)) (.fork (leaf 52883652708) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4243835) (leaf 84122371432583)) (.fork (leaf 58203051) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 4489675) (leaf 134702591025205)) (leaf 472101184289)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 66527500755017)) (.fork (leaf 56695539) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4440523) (leaf 124801751244899)) (leaf 455456154355))) (.fork (.fork (.fork (leaf 4292939) (leaf 97318524280879)) (.fork (leaf 42686259806) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 5014110) (leaf 138005018599603)) (leaf 44535120011273))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 62129722466349)) (.fork (leaf 55990941) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4424105) (leaf 119311307448473)) (.fork (leaf 443509318355) (leaf 1252872095844639916863203786938)))) (.fork (.fork (.fork (leaf 4260209) (leaf 96210556149775)) (.fork (leaf 58384753) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 4522453) (leaf 138001260044443)) (leaf 11545476112387)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 68727597867061)) (.fork (leaf 57285435) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 4465183) (leaf 131404458745903)) (leaf 461899391749))) (.fork (.fork (.fork (leaf 4325665) (leaf 101716973740085)) (.fork (leaf 47245819920) (leaf 1143928535577249675705230868622))) (.fork (.fork (leaf 54319569) (leaf 140200686117039)) (leaf 53332555735117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 53332690001999)) (.fork (leaf 54532587) (leaf 140204577906811))) (.fork (.fork (leaf 4334095) (leaf 105015105675311)) (.fork (leaf 49796268086) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 4227449) (leaf 69826975162455)) (.fork (leaf 57645927) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 4473303) (leaf 132506789159081)) (leaf 464718308107)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 65427854876743)) (.fork (leaf 56318661) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 4424157) (leaf 120407194820635)) (leaf 450892194535))) (.fork (.fork (.fork (leaf 4276531) (leaf 96214716899367)) (.fork (leaf 38521659407) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 4538769) (leaf 138003542139035)) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 57731273482311)) (.fork (leaf 55401045) (leaf 141304358969537))) (.fork (.fork (leaf 4407763) (leaf 113812943986823)) (.fork (leaf 54628696190) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 4260129) (leaf 89619258433539)) (.fork (leaf 58384685) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4506001) (leaf 136903762043033)) (leaf 473980461859)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 67626072694811)) (.fork (leaf 56892171) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4456839) (leaf 128108474212521)) (leaf 457335431929))) (.fork (.fork (.fork (leaf 4301323) (leaf 99513654550581)) (.fork (leaf 43488321625) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 53002939) (leaf 139104396091565)) (leaf 53331750395977)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 56628540203047)) (.fork (leaf 54893079) (leaf 141303419314385))) (.fork (.fork (leaf 4407687) (leaf 106115557138605)) (.fork (leaf 51944013910) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (leaf 4243797) (leaf 80823165411331)) (.fork (leaf 58039191) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4489645) (leaf 134702322065461)) (leaf 470758843163)))) (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 66527500640329)) (.fork (leaf 56564451) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4440501) (leaf 124801482776643)) (leaf 454113813233))) (.fork (.fork (.fork (leaf 4292891) (leaf 97318389293101)) (.fork (leaf 42414448713) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 4563499) (leaf 138005018271867)) (leaf 44531361898505))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 62129454243881)) (.fork (leaf 55958169) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 4424081) (leaf 119311039013061)) (.fork (leaf 442166977231) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 4260191) (leaf 96210421866511)) (.fork (leaf 58384737) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4522399) (leaf 137997233119323)) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 68727060930605)) (.fork (leaf 57252663) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 4456953) (leaf 131403384938543)) (leaf 461630923525))) (.fork (.fork (.fork (leaf 4325659) (leaf 101716973494325)) (.fork (leaf 45636067449) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 53959077) (leaf 139105067229307)) (leaf 53332287348821))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 53332690051105)) (.fork (leaf 54712833) (leaf 140204578857083))) (.fork (.fork (leaf 4358445) (leaf 106113677861009)) (.fork (leaf 51004375112) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (leaf 4243757) (leaf 69827243728991)) (.fork (leaf 57842559) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4489613) (leaf 132507057823917)) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 66524279136309)) (.fork (leaf 56498907) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 4424189) (leaf 122609573945543)) (leaf 452503003883))) (.fork (.fork (.fork (leaf 4276569) (leaf 96217938911367)) (.fork (leaf 40266702889) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 4555177) (leaf 138004481728683)) (leaf 40133315338245))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 62128917192721)) (.fork (leaf 55777923) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 4407791) (leaf 118210990497927)) (.fork (leaf 440421933773) (leaf 1242968575382764907675556167798)))) (.fork (.fork (.fork (leaf 4260159) (leaf 95117218521101)) (.fork (leaf 58384717) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 4506065) (leaf 136905372803301)) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 68725987057693)) (.fork (leaf 57072417) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4456897) (leaf 130303738880045)) (leaf 460020114175))) (.fork (.fork (.fork (leaf 4309293) (leaf 99517816021045)) (.fork (leaf 44562194537) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 53746059) (leaf 139105066262651)) (leaf 53332287299617)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 56631493189671)) (.fork (leaf 55073325) (leaf 141304224686273))) (.fork (.fork (leaf 4407731) (leaf 109411004637315)) (.fork (leaf 53689057392) (leaf 1223161534459014884902752075886)))) (.fork (.fork (.fork (leaf 4260105) (leaf 85218258280467)) (.fork (leaf 58383297) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 4489695) (leaf 135804653068487)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 66528305913909)) (.fork (leaf 56728311) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 4440541) (leaf 125906229502117)) (leaf 455724622579))) (.fork (.fork (.fork (leaf 4292961) (leaf 97318524526761)) (.fork (leaf 42951385169) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 5021748) (leaf 138005152948451)) (leaf 51129505521691))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 65426780774423)) (.fork (leaf 56138415) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4424117) (leaf 119311441666201)) (.fork (leaf 443777786579) (leaf 1267728283084202655529647472768)))) (.fork (.fork (.fork (leaf 4260223) (leaf 96211495673895)) (.fork (leaf 58384765) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4522489) (leaf 138001394393243)) (leaf 18143082831881)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 69825498701903)) (.fork (leaf 57449295) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4473241) (leaf 132503030849709)) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4325729) (leaf 102815008776219)) (.fork (leaf 48051224604) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 54352341) (leaf 140202699579551)) (leaf 53332555767885))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x6640d1817e8e9f00040058009002a001c00980050022156c2ae85570aaa125424b84a70a3a005c00f81e5005e00f40258303061a0c5c1928049058a0bb4248849307720eec1e682c305f20bf41d981e7052a07a419581eb03de07cc19c81f90402082410882190e8a078416d81d90e9609a412f83810496090c11d823306be08ac3a6831d069a0d443a7830106660cec0fd82030416084c10d8349069e08a41ab835d061608c428a851304720dac1208371062209241bb83f906fe09741c38267063209bc30585d904ee0c841ca83a5050a0e741d1829307620a7c1db82a305560abc15982b7064e18ec16683e105f613343a8817f0346064435982df0d1a198c23f843b0626160c18f47518002005c00e804b058a0eec1e6874503be078435e86bb09e20b2c2958307062a11f424284170c9a139433a474f8002002c001800f000e004c00885570a3a005c0f2830d062e0b143a281e105b607643a582690946151c18c838706fe0924120823904620d741aa830b0a2a145c28985110a321af436d817f034606623a6c0010016002400a8003001e001c0098005002215642ae85570aaa125424b84a70a3a005c00f81e500960c0c1868317064a0b14248849307720eec17c82fd03ce07a419581eb03de07cc19c81f90402082410882190e8a077c0f082db03b21d2c13485cd0b9616542b5830906420c6c1a6822706b608bc11b823f048e0df43a4832f05fe12841e58319070a0e1c133837f071e092413c824104fe08e41b4828504620c441d1835d07f20a4c114835507620d3c185829f0436145428b85130546084c31d820b059a080c0fd833b06660c0425185190d7a1b6c0bf81a303311d26000800b000e004c2ab8555094e1474181830d062e1d2c134825f0702092c121823b04660d7c11581f50e920cec10d81fb0426082c101474b800e004c2ac855b0aba0c9402482c307660a5413882790e960c742ca856b06420c6c1d28391050e0a0413d474b800e004c2ac855d064a012416183b3052a0a3c1448399072e09ec1438391074a0c6c2c983208e8f00040058009002a000c00780070026156c2ae85570aaa129c28e8303061a0c5c192804905860ecc14a828f0512175c2e5854909fe0c8418e831906020e941cc8335050e09ec19e874703fa09a41028387041a0dfc10a8249043a09041118239045208c41ae47498002002c003801300221554253801703ca0c0c162874503c20b6c0ec834f06a20d5c10e830b042a145428b8513041a08140fe833d066a0c04288851909461b6c35e8199034605fa3a3c007002615642ad8271072209e418d83970ad60c723a2c1dd03b5) (ReplayFast.packedGroup 3 0x8a4137835d04ce08c412e823906fe092412047458002002c00480150006003c0038013000a00442ad855d0aae155424a8497094e147400f81e500960c0c1868317064a0124248849307720eec17c82fd03ce07a419581eb03de1d140ef81e105b607643a582690e9a0c740f8832f03da0bfc19684a107960ca43a783090b7e170430485d70a9213fc190831906020e1c199837f067609240fd8241040608e4105823104260d7410d82290442088c113835506920d6c185822f0a2a144c11b8369047e0c44123837507f20df41c2826704de09dc1ca828507460a4c1d8829f076e0a8c15582b3064e18ec16686db0ea2)) (q (ReplayFast.packedGroup 1 0xc3418b832500921d3418e87450e920c2430485d709fe1d1c19083010b6e0cd4193833d076e07f41d88205052608341d18215050a08741ca822304ee) (ReplayFast.packedGroup 0 0x800b00120054001800f000e004c2ad855d0aae1554253851d0606)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x1000000001401000000000001200008110000082014000010400800041000200 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000001401000000000001200008110000082014000010400800041000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xec419382930b6e0a3418c8287070a0e5c1338279071d1d36000800b00120054001800f000e004c2ad85570aaa125424b84a70a3a012c17d8303061a0c94024849109260b0c17c82fd0766079c14a8329065a07b43a4831d0e9608a41ae823104720904124825104b60994136827507260a0c1d283a1050e0a441cb83af04f209c4134825f04aa0934122823d046a0d84116874d0e9e1d4415b829f07620a4c1d18285072a09dc137826704ba0e141298319049616dc2508243064e0bfc11d8609066208cc18481f706be0cf411581fd06a2081410e821504191d46000800b00120054001800f000e004c0088555092a125c2538017003e079401e804b05f60c0c16282ed0922124c17c82fd03ce0ca419681ed0e8a078416d81d90ea211a423585b709421a2c19382ff059a1824198830903ee0d4c19e821f03fa085c102820f041a081c10a81ff043a0cfc1a8833706b20c0418584a30a32145428b85130d7a1b6c0bf81a303311d46000800b0012005400180070026001400885590ab615742ab8555092a125c253851d002e007c0f2804b05f60c0c1868325058a124424983b907760be417e81e706520cb40f681f10e8a077c0f082db03b21d2418e874b04520d741188239048209241288319070a0e1c133825304de0e3c12582770636090c1b883950b2608ec1b58285073a08cc1b2831107460d7c149822b06ae0ec4112830b053e087c28a85170a260a8c1608217041e081c0ff833f0ea2120419386a50c1217ec0898309022a0d44085821d0c7208541e583f90c76083416682050db607f40cc833d03460cd40bf830109461af23a8c001001600240018007002600142ad855d002e007c0f2802f007a012c16282ed0922124c1dc83bb0e8a077c16d81d90ea20c9c35285fb02260454085863907960fe431d868d059a0b7c21983ed07ce1b6c18f8313061e06642c685270346061437647518002002c0048015000e004c0028555092a125c2538017003e00940f2803d00960bec18182c505da124424983b907760be417e81e706520cb40f681f10e8a077c16d81d90c0e120c24386a905a611f43a88301066a0cdc19e833103fa0bfc10283cb07f218ec106868d059a08541f683e70db60d2c189830f02820c1c292852702a213c427981170d551d4600a8003001e1d2428884ff0db61cec0a0815102651d3e000800b00120054001800f000e004c00280110ab6155c2aa8495092e129c28e801f004a0794017803d00960bec181830d064a0bb4248849307720eec17c82fd03ce0ca419681ed03e21d140ef81e105b607643a4831d0b92182c2a385490b860c9c180830909061204243833506a60cf410f81fd042e0814107820d040e08540ff821d067e0d4419b822b06b20cc41af830b05fe08cc28a85170a260f2c11d836d04860dcc188824b07f2094c12e826704de09dc1ca8285073a0e8c14983b1053e0a8c15b82c10c761a3435482cd05be10cc1f682d3063e0c4c36d85910a4a050437c815102491d36000800b0006003c0038013002215642ad85570aaa125424b84a70a3a079402582fb06060c3419280490922124c17c82fd03ce0ca419681ed03e21d1416d81d90e920c743a5822906ba08c411c82410492094412d826504da09d41c983b7076a0ec415782b705260e8c142839b072a09dc137838d04ce0c6c12e838504a6092c121837104760dac119836506220d7c11583570616144c3a683190a8e15241808309066a0d4419e821d03fa085410682048e9b00040048003000a004400b81e5005e00f402582c505da0ee41e6874505b60764234846b08ca1a3433082df08660fb41f3856d063e0c4c18785910b1a149c3768721030a068c0d0474b8002002c001800f000e004c2aa8495092e129c02582fb0606124424982f905fa079c194832d03da07c40fa833b03f6080c10582130436088c1a7821d0612085427f820d0602081419a81fd06791d26000800b00120054001800f000e004c2ac855d0aae155424a8497094e147400f804b05f60c0c18683250092124424982f905fa079c194832d03da07c40fa833b03f6080c105821304361d1c13d860d0b9a172c2ca856b06120c8418d834f072208a4134835d046208e4120824904a2096c132838d04ee09f414183a105220ebc3a482cd0e960b043a683190b6e128419382ff076e0cc41d881f705260cf41d181fd050a081413f820d04f208541c7821d04ce0d4412e822b04a60d7c1258233048608ea3a6c0010016001c00980110aae155424a8497094e147400b802503ca012c17d8303061a0c9402482c50922124c17c82fd03ce0ca419681ed03e207d419d81fb0406082c109874503c20b6c0ec8385070e099c129838f049609e4121827f04760a1411983a306be0a4c115835707620d4418583b70692145428b8513064e120c24084870d520b4c23e86db060e066427881a302fe1af23a5c009002a0c9414f83b507620c9c14985b707460c64142838504fe099c13c838e8e93002400a8003007a0bb43a4831908d211ac2db868b064e0adc1da4749807a0c9402482ed070a0e1c1338253071e092c13c824304fe0dac142831107460a4c1d8829f076e0adc19384810d160fec3434747800e004c2ad855d064a012416183b3052a0a3c144828107320a1c18e83a50b2a0c823a2c1dd03b5) (ReplayFast.packedGroup 3 0x155424a8497094e147400b802503ca012c17d8303061a0b14248849305f20bf40f38329065a07b40f881f5067607ec101820b04261d140f082db03b21d1c13d874b0e9a0c842f0860f0bb2175c2c985db06120c6c1c882690e9e0b042418481090e16dc354831905a611f41c382530496090c11d823306be08ac1ab8351061608741a48515042a0c1c10684f109e6081436c81fd02420cf40a8833502720c0428886bc8e9f00040058009002a001c00985590ab615742ab851d061a0c943a4831d0e9608a41ae823104720904124825104b609943a683210c1e17642c9831b071a09dc1ca828505160a441d7829f076a)) (q (ReplayFast.packedGroup 2 0x79c194832d03da1d2418e874b04520d74118823904820924128874d0642183c2ec85d70b260c2418d8745064e0edc1d88293051a0a1c1cb8279071e099c12e838504a60c6412584a104860bfc11d8331046607dc1af833d045607f41a88205043a085410647458002002c0048015000e004c2ac855d0aae) (ReplayFast.packedGroup 1 0x800b00120054001800f000e004c2ac855b0aba155c2aa8495092e129c28e804b05f60c0c18683250092124424982f905fa)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x1000000001001000000000001201008110000082018000010400800041010240 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000001001000000000001201008110000082018000010400800041010240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0xbb4248849307720eec3a281df0e9a1d4c34584810d4a019c0898089022a01bc0858639079618ea3a9c0010016000c002804b0922124c1dc83bb0e8a077c03f80b901120304028808d0c720f2c31d474d8002002c00480150006001c009800500220f0c2ac855b0aba079401c804b0922124c1dc874503be0b6c1e381d905d21d3403f80b901fe0224060810700a2019c034808f013203b431c86a507960fe430384830902121c35484c1097a1904319856d085e1a423a6c0010016002400a8003001e001c00980110ab2156c2ae85570aaa125424b84a70a3a005c0f2803d00960c0c186832500920b14176849109260f0416182f905fa0ecc0f3829503d20cac0f581ef0e8a078416d81d90e9209a412f8255049a09143a6831106da08cc1af822b0e9e0c04199833b03f6080c105821304360884113835b045e0da4120824904a21d4418485c10c12175c2e585490b760c8418e8319074a0e1c1c2828704a6099c1cb824b04de09e4121837104ee0e3c1b58395063608c4142839d0abe0d741d1822906aa0a4c111830b0762087428a8513076e0854193820d090208143438343085e0fa4182831f062613442c885250d861b3409d815102391d46000800b001200540078007002600442ab85550ac6125424b84a70a3a005c0f2804b06060c34162849109260f041e782f905fa079c0f4832b03d61d140f082db03b21d24134825f04aa1d2c1a8834f06ba08741ab823106ca0854185836b061e083428a851304860814125837903fa0d0c129833d060a0e1c19a84eb09a20c6419786c30bb217342e282ff027605b41fe815102f60c54096815d0a561c6c2b087008e9f00040058003001e001c00985570aaa125424b84a70a3a012c181830d0922124c17c82fd03ce07a419581eb03de07cc19c81f90402082410882190e9209a427f854706120c641a6874b070e0d7412982310496090c1b54749800e004c2ac855b0aba0c9402482c307660a543a4827b04e20e4413c831b0ad6164c18e8321072e0e94143474d8002002c0048003000e004c2ad855d007a012c176849109260fec1fc86870c72120408586a5022a044a3a5c0010016001c00980110aaa125424b84a7002e07940258303058a124424983c105f20bf40f381e9065607ac0f781f306721d140f082db03b208a41aa834f0616086c28a85170a26084c105820303f60d0419d8305066613ac26883010d86144428c81810db6068c0cc4749800e004c2ad855d064a012416183b3052a0a3c144828107320a1c18e83a50b2a0c823a3c0090006001c01e82ed08d211ac233868b00fe0224030867d088e19da3a2c1dd03b5) (ReplayFast.packedGroup 4 0xb14176849109260f0417c82fd03ce07a419581eb0e8a078416d81d90e9209a412f8255049a09143a683e3059a0f8417f832f03ea0cec0fd82030416084c10d846b0b6e119434680b9056e03043a9809306121d541a7831106da08cc1af822b06ae0d44185821d0a2a144c10a820d040a07f41a1833d060a0cd427584d106021b0c25181a90d7a07140da474d8002002c00480150006003c00380130022155c2aa8495092e129c28e8017003a009c0f2803d00960c0c18682c505da124424983c105f20bf40f381e9065607ac3a281e105b607643a4826904be095412682450e9a11a423585b70942119c23287470d160bfc165807f01720adc1978089018207d4027806101260cec31a81fb087e080c33f820b083a0b54109821b04421d4c184874b069e0d74118875506220db41b5823306e60d7c189822b06ae14941a8830b043a14542898215041a08141a1830509d6134436186ab0276054408b47558002012c1dc83cd07ca19723a9c0010016002400a8003001e001c009855b0aba155c2aa84a70a3a0c0c18683250c12175c2e584ff064e0c8418e8301076a0cd41d7833d052207f41d08205050608341c9821504ea0874136822304ca08a412d835d04a208c4124824104711d36000800b0012000c0038013000a156c2ae803d0096)) (q (ReplayFast.packedGroup 3 0x121c354847d059618d23a4c00100160024001800f000e004c2ab8555092a125c253851d0072012c181830d0922124c17c82fd03ce07a419581eb0e9209a412f8255049a09143a683e105fe0cbc0fa833b03f6080c1058213043608843a282e908d20db43a7823306020d7c19a822b067a1d440fe8309040a15241068319042a0e1c10e82530446092c114824306ba0dac11847458002002c0048003000e004c2ad855d007a012c176849109261d341f183e10e8a18e4028810b0112045403f81130d1a120435247458002002c00480150006001c00980110aae155424a8497094e147400b801f03ca00f40258303061a) (q (ReplayFast.packedGroup 2 0xc00380130ab615742ab803100961244249874d07c21d1420784690c72022c06b810b0182039c08a80b5019a044c35284870e920c441ff874f0cfa0b84336474f8002002c00480150006001c009855b0aba0074025849109261d341f08745081e11a431c808b0216030408a80a5017e044c35286070906) (ReplayFast.packedGroup 0 0x800b0012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x1000000001401000000000001201008110000082018000010400800041020240 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000001401000000000001201008110000082018000010400800041020240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x12c1868325079a1d140f082db03b2133426e83690e9e09043a4823106c6092413c835d04a209c41148355070a09a41a7830b04ce0e1c18485150a2e09bc12985c10b9609dc12586db063a0e541b881b9050a0e7418981c50746069c14986b307620b7c2c18529053e0c7c18782ad0872106c32b47618002002c00480150006003c00380130022156c2ae85570a3a126c01281e5061a0c943a281e105b6076426684dd0b92182c2ec85cd0a92170c3a68321063a0c2413c834f04e208a4134835d04be08c412a8239049a09143b08483090e1d8c188836d06d608cc1b2824306e60d7c125835704a60c2c12e85150a2e099c1378277072a0a141d1829307620a7c15a82c10cf61aa420d841d05a60c3c18986db0a5206e435981c5034d1d8e000800b000e004c0088563094e147424d81e5005e1d1416d81d9099a13741fc875305be0fb41f386b3026e06440a881a3024a04b40bf81850e361d4429086f106260dcc11d8365061e1bb42b486e68ec3002c008849b03ca00bc19280490e8a0b6c0ec84cd09ba1d741938311076e0fe41d8875305260b7c1f683a30d660a1409b8191072a05440d18277024a05fc137875104ce148412e86f104a60c4c12583708ebf00040058009002a000c0078007002600442ad855d0aae147424d81e500760c3419280490e8a0b6c0ec84cd09ba120417584070d4a019c0808089020e01e403d80f10eae1d7c3598137032205440d18119024604940bf87590ea20c8429087610c1617342a485c3064e0c7418486f1076e0d3c18983b104520a4c1ae83a304620a1411c839506e209dc125826f04a6099c12e47618002002c0048015001e001c009855b092a125c28e81e5064a01243a282db03b2133418c86bf0c12172c193831d0dde0edc37883b106260a4c1b783a304920a141288395070a09dc13782668ebf000400380130ab2156c2ae802f00960c9402483cd05860ecc14a82df0eb60c441b482410e92092413c825104e209a43ae83190e9e0e141c3836304ce094c137838f049609dc18d83710ad6164c189831d0642160c2948395074a0c3c1ce841b0cae10e418f475d8002002c00480150006003c00380130ab615742ab851d061a0c94024860b0bb217342a4832706420c7418483b7069e0ec4114829306ba0e8c118828506d60e541218277049609bc129826704b91d6e000804b07720f341fc865c8e931d343a483188eb300040058009002a003c24a84970bb2175c35f47578002002c00380130ab6155c015804b09220b6432d47558002002c0048003001e001c00980110ab615742ab8555092a125c253851d093600ac0f2802f00960c0c186849109260ee41e682f905fa079c0f4832b03d607bc0f9833903f20804104821104321d1416d81d9099a137425284a309fe151c1848319069a089c1ad874b06160d541ae823104721d3c18883f90ea205fc0d181910d660b7c3a98481080e1a9403381010112041c03d80f10cba0b6432d47538002002c00480070026156c2ae8557005600f402582ed09220ee41e6868d00fe02e404480c100b6018403380930d4a197424382d90cf6107432d475189361d140ef81e10d7a13dc35b474f8e920dac13c824304e2092c134838704a51d2e008849b03ca1d140f082db03b2137428a85170a321af436d817f034606623a4c009002a001c00980110ab2156c2ae849b004e0794192804905860ecc14a874505b6076426684dd04fe0a143a4831d0baa18342ca856b0ba20c8418d83a507460a1c1498281076209ec14f83b707220ad419382690902121c1c3867b04a6106c20e82d50496090c1b8836b06260d8c18785290d661bcc09b815102491d26000800b001200540038013002215642ae85570a3a126c01281e5061a0c9402482c307660a5414782890e8a078416d81d9099a13741cc839704f60a1c14683a505260c841d8860f0b260a7c1db831b056a0b0419383910906120424382690d5219ec1c382d308361074129824b04860dc41b5831304620d8c1ae830f06aa14a418586b30a2a145c36d81a7038a06e23a3c001001600240018007092a125c00f804b0922124c17c82fd03ce07a419581eb05fe0cbc3a382cd0c7a01c4044805100c218e423584670cfa111c33b47478002002c00480150006001c00980050022156c2ae849b00420794017803d00960bb424884930e8a077c0f082db078e076426684dd0e8e1d2431c80510116042c04480c1022a01cc03f80b5017e044c35286070906120424386a90d161a1c33d84c3097e0fec16f841b084e0c4431782cf0c7e13d43a584a509461acc35e8191034605fa3a5c0010016002400a80070026156c2ae85570aaa125424b84a70a3a012c181830d064a0124248849305860ecc14a8301066a0cf40fe8205041a085410e822304520d74118836b0486092c129874b04d209c413c874d0e82175c2e58321063a0e9414383968e9b002400a80070026156c2ae832500920b0c1d982950bb21734190831d074a0a1c1cb474b8002002c001800f000e004c2ab851d061a097c1c38255063209342a4824506120db41a8823306be08aa3a4c0090006001c01e82ed08d211ac233868b00fe0224030867d088e19da3a3c00100160024001803d00960bb4248849300d6030c04480e700a2037c31c846908d61a2a3a2c1dd03b5) (ReplayFast.packedGroup 6 0x1d26000800b00120054001800f000e004c2ad855d0aae147400f830d064a0b34287830b06aa0d74118823904820924128825b0e92099418c826d0c1617642e685490e9a09d4190831d061209e41c9834f04e20a0c13483a104be0a4412a83af049a09143b547738002002c00380130aba155c2aa8495092e129c28e801d003e00bc01e804b06060c34192804905da124424982c305f20bf41d981e7052a07a419581eb03de0b2c3b982430496094c12e826704de09dc3bc876f05be1dc4166850f094a1a2c185830107f20ccc188833b03f6080c1058213043608841aa835d04621da4184834f06ae0d7c119836d048a093412a825f04d209c413c874d06321d9c1c4832104d60e941398287050209ea3b4c009002a000c00780070026156c2ae832500920b0c1d982950bae172c2a48321063a0c641d282870ed11de60048015000e004c2ad855d00fe1de4044844100ce1a9430384830ed91d1e0048003003a007c017803d05da1d1c165877708d2119c3bc868d0d160b7c16687708ef300040058007000a126c010804b09261d140ef83c700fe037c04480e7009e018406180c50c6a10fc20b867f0836109c31783c5059e0f2431f47778002002c001804b0922124c31c80010016002400a80070026156c2ae804b0926022c08580c1022a029405f81130c6a1a9421f86070906120423e86a88eeb00040058003001e001c0098555092a125c253804b0606124424982f905fa079c0f4832b03d607bc0f9833903f208041048211043213fc3a5830906160d541a647638002002c00380130aae155424a8497094e147400f804b06060c34248849305f20bf40f381e9065607ac0f782cd0a1e12943b1830b060208c4199835d06760d540fd82210406086c109820a8ee700040058009002a001c009855b0aba012c24987730112013c03386350d4a10fc30384830ed91dce000800b000e004c2ab8555092a125c253851d003e00bc0258303061a124424983b907760be417e81e703d20cac0f581ef00de01fc3b782df0ee20b3428784a50c760c2c18083f906660c4419d836b03f608c4101835d04160d54109822104351dc6008849b03ca1d1416d81d9099a13743a886b302fe068c0c8476f800600f4176868d07be1a1a3b6c0010016012c249804f00d218d423e86a88ed7000400580070026155c28e801f007a012c18682ed07720eec166850f06160d5c1af823306da0c441fc863b011a0a8c06083b501720c9c240868a8ebf00040058009002a000c0078007002600142ad855d0aae155424a8497094e147400f803d00960c0c186832505da124424983b907760be417e81e703d20cac0f581ef0e8a077c3a384a107961d541808333067607ec101820b0426086c110822706b608bc11b875f059a143c185835506ba08c411c82410492094412d826504da09d43a483190c1617642e685490e9a0c8418e830904f20e4c1a7827105060d5c13483a106be097c148823304aa0ebc126824506da0c441fc863b011a0a8c06083b501720c9c240868a8e9300040058009002a001c00985590ab615742ab851d061a0c9402482c307660a541c2826704de09dc3b184810e921d9c19083a5050e0a0413d8769063a172c2b5830906360d3c1c8835704d20d7c1c3823304a608ec12582428ed30004025832507720eec1ca8397050a09e41d18271052609a41d88387053e094c151824b0c76090c1fd836b06211d9e000800b0012005400380130ab2156c2ab851d061a0c9402482c307660a5414782890bae164c2ca830906360c741a7839906ae09ec1af8391046609a411d83870486094c12547638002002400380130ab2156c2ae804b064a01241dc83bb05860ecc14a828f05121a94033808900de18ec1fc831106d6090c1258253070e09a4138827904fe0a143b283210b26165418d831d07220e6413d47658012005400380130ab60c9402482c307660a541d283a3050e0a4c1cb83b1063a0edc30683268e9300040058009000e004c2ad855d0aae00c401e804b05da124c1dc83bb0d0e01fc05c80890182017c0308067011a1a9431d848707fa19f4170866c8ebf00040058009002a003c00380130022156c2ae85570a3a126c0f2802d005e0c34192804905860ecc14a874503c20b6c0ec84cd09ba1d7c3b083190eb20c841d2875306220da43a78749048208c420e842b05ba09241ae825104520d541c2834f0616099c18485150a2e09bc2e085cb0db609dc18e81b9072a071414281a707461acc14982df07621994158829e8ea700040058009002a003c0088495092e126c0f2802f0e8a0b6c0ec84cd09ba0fe43a982df07da1acc3b281370c12054408c86be8eb300040058009002a001c00980110aae147424d81e5005e0c343a282db03b2133426e85d70eb20c2408c834f02a208a409b835d0d6608c416f82390e9e0c441fc87528ecb00040058009002a003c00380130022155c24a84970a3a126c0f2802f007a0c34192804905da0b0c1d982950e8a078416d81d9099a13741d28287050209ec139826b07120954126874906220fe43a982df0d6604dc0d38151038a0464091812b03721d6435f87170b7e17042e587650ec60d741aa830b0a2a1b6a3b2c0010016125428e802b05b21bba3a4c0010016002400a800f000e004c008855b0aae147424d81e5005e)) (q (ReplayFast.packedGroup 4 0xa0413d874b0436084c105820303f60cec19983010a8e0c641c3826904e209e413f876505091d2e000800b00120054001800f000e004c2ac855b0aba125424b801d03ca00ec02584910e8a0b6c0ec84cd0e8e1204175840708d61a9404d80c1014218c43af82cb0eba0c6435f83870e961b04134830b0bf20e443b3873b0ad60c6a3b9c009002a001c009855b0aba0c940248747090218242eb85cb064e0c8418e83b7072a0ec4142829307451dd6000800b00120054001800f000e004c008855b0aba155424a8497094e00740f2804b0606124424982f905fa079c0f4832b03d607bc3a281e105b6076426684dd0e8e1204203846b0d4a026c06080a10c621d7c165877506020ccc19d81fb0406082c109821b04421d741aa86bf0616170428a86da8e8f00040058009002a000c007800700260014008855b0aba155c2aa8495092e129c28e849b03ca00bc0258303061a0c94248849305f20bf40f381e9065607ac0f7874503be078416d81d9099a13743a384a107961dcc3aa830106660cec0fd82030416084c10d8221044e0d6c11787490ec20c643ac83210ea60c441b4874f048208c4124835d04a208a41aa8385069e0c2c13383090a2a145c13785c10b961b6c13b831d03720e540e28285034e0e8c359829305be0ec43b782b7053d) (q (ReplayFast.packedGroup 3 0x2400a8003000e004c00280110ab2156c2ae85570a3a126c00e81e5005e012c18683250092124424982c307660a5414782890e8a0b6c0ec84cd09ba1d1c240840708d61a94033809b0202044c04480c1020e045403d80a101e2042c31887570c721d7c16587510ee204e40bf82df02a2068c3ad8119023604cc0c8819906221abc280877506ba08c41b582430496094c12e826704de09dc3b9874b064217642c9859506320c6c18e8387073209a413d83908e97000400580090006003c00380130aaa125424b84a700960c0c19280490922124c16182f905fa0ecc0f3829503d20cac0f581ef0e8e120423583a5050e) (ReplayFast.packedGroup 2 0x2002c0048003000e004c002855b0aba155424a8497094e007c02583030922124c1dc83bb05f20bf40f381e9065607ac0f7874503be1d1c240846b0d4a019c0898089022a01bc085863907961d5c16684a50ec618ec180831907f20ccc188833b0eba07ec10d82030426082a3abc0010016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x1000000001401000000000001202008110000082018000010400800041010240 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000001401000000000001202008110000082018000010400800041010240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b0591)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x4 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x15)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x400000000000000000000000000000000 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x4 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x2400a80070026155c2aa8495092e129c28e852d002e012c181830d058a124424982f905fa079c0f4832b03d607bc0f983390ea209a430385b706320e1c129824b048608ec119836506be0d5c1a7821b0426082c10181fb06820cec18281f507a20f040f8830f03da14bc196832905f6129435b813902a204a4099873b0bc21774384475d801200540038013000a15642ae85570aaa125424b84a70a3a012c181830d064a0124248849305860be417e83b303ce0a540f4832b03d607bc0f983390e8a077c3a882690eba16dc18c8387070a094c133824b04de090c13b823b06d60e54119831106be0d5c1a7821b0426082c10181fb06820cec0fa81f1065e07b417f832d07960fe41948759072e09e41c7831b0b260c841d2875a8eb3007c025832500920ee41dd82c307660a541478287073e0a3414983b1053e0a8c15782b70c760b343ac475d801200540018007002615642ae852d002e007c01d803d064a012416282ed0ebe0b3435e875d02720c840a885e10c1e164c2ee81290e120c9c18d870d0a620edc1c682eb076209dc1498395051a0a141438747072e0adc13c838f04ce09741c282530632092c234824306e21a341b5831307da0c423afc0090006001c00980050ab61574025849109260ee41dd874503be1d44134874b06321a941c380670226094c0448115049601bc08582430c720dac1e5831107f218ea3a5c003001e001c0098555092a125c253804b0606124424982f905fa079c0f4832b03d6128417f832f03ea1d2c19d821b03f6084c10582028ebb005400380130ab214b400b832500920b1435e813902a2046c0998755064e1cec1db859307620c6c149838d074609dc14283948eab14b40f2874505b607642fc85ff0d811d4e00480150006003c0038013000a15642ae85570aaa125424b84a70a3a07940258303061a0c94024849109260b0c17c82fd0766079c14a81e9065607ac0f781f306721d140ef82db03b218342e685cb0b2a15ac190831b074a1d4c129824b048608ec119835f0eaa0d3c10d82130416080c0fd8341067607d419981f1065e0c040f682ff099e0cb425083cb06520c643ab830b06aa0d74118823904820924128838504ce0e3c13c827f050a1d6c1d1832705260edc1d847578a5a005c162874503c2145428887570d7a06640d1817e8eb7001c00985570a3a007c025830d064a01241dc83bb05860ecc142839d07460a4c1d583b1053e0a8c15782b7057a1d6c3ac82cd0a2218ec18583f906aa0c441ae836b04611d6e3a281df03c2168427a84f906460c1424484590d391d660038013000a00442ab851d0a5a005c0f2802f007a012c18682c505da0ee41dd83cd0e8a0b6c0ec86bd02fe068c0c881990eae0c2c1aa835d046208e41b5837106220fe431d83e105f6137435982df0d1a198c23f843b0626160c18f4757802207943a281e105b6076428b85130a321b6a3aac003001e001c00980050022155c24a84970a3a14b400b801f03ca012c1868325058a124424983b907760be417e81e703d20cac0f5874503be078416d81d904520d5c3a7835d06160cbc11885150a2e144c17f823906d612841e5824106220c6412483f904a20e14133838f04f209fc14283a305260ec414f82a30c760b3435e813902fe05440d1811903321afc28c86da8ea7002400a832500921d44134825d070e099c18c838f0b6e09e4193827f076e0a141d8829307451d4600380130ab2156c2ae832500920b0c1d9829504e209e43a8831d0b2a15ac190831b074a0e44143828104f51d4600380130ab21574192804905860ecc14a828f05120e641cb827b050e0e441d2831b0b260c823a7c007002600442aa84a70a5a005c0f28303058a1d140f082db03b208ac1ab83510616087428a85170a260854106820503fa0cf419a83010a22146435e86db02fe068c0cc474d802a000c007800700261554253852d002e0c0c162874503c208ac1ab83510616087428a8215041a08140fe833d066a0c042a385110e761af4099815102711d2e00480150006003c00380130ab2156c2ae85570aaa129c28e803d06060c3419282ed08d211ac2db84650d1602e415b80c1053e024c1d882930e8e0a143a483210e960c6c2b5831d072a09dc137826704ba094c1258243047608cc1af822b0e9a0c2430484ff064e0c041da8335075e0cf414881fd07420814141820d0726085413a821d04da088c132822904b60d7412882310492090411c474d800e004c2ab8555094e1474296801703ca012c181830d058a0ee41e6874503c20b6c0ec834f06a208a41ab821d06ba0c2c10a82310a2a083411c836b040a0dc418881fd0cba0cf41f6833506260c042a885250a22146435e86c10272054408d474b8012005400380130ab6155c28e830d064a0e2c13a874b063a18342e5832706120ed41a783af04520a441ae83a104620a0c11c827d048209dc124838d04a2099412d474b8012005400380130aae14741868325072a0e4c13b8283071a0e84132829104b60ebc12883b504920c9c120860904720c24118834f06ba08a23a4c009002a001c00985590ab6155c28e830d0bae164c2ca830906360c741a78395045209dc1ae838d0462099411c825b0482094412447478012005400380130aba0c9414583a305220c841d7860f076a0c9a3a2c1dd03b5) (ReplayFast.packedGroup 6 0x15742ab8555092a125c253851d03ca00f40258303061a0c94176849109260ee41dd82f905fa079c0f4832b03d607bc3a281df05b607643a983090bae172c27f8321063a0c04199833b03f6080c105821304360884113835b045e08dc3af8223043a0854106820503fa0cf419a832f05fe0f2c3aa863b011a0a8c060829f01720ec43458685052611fc1d1828507360e5413b826f071a099c18d838504a20924120836f04720da41898363062214c421987570afe0c7a3aac009002a000c0078007002600442ac855b0aba155c2aa8495092e129c28e852d002e012c181830d064a0124162849109260b0c17c82fd0766079c14a81e9065607ac0f7874503c21d4c18485bf0bae172c27f85bd06420c7418083a506660a1c19d839703f609e4101820b0426086c110822706b608bc1fc83fd06220da41b58241046209241bb835d04a20c541aa83850a560c2c1338515071e1ae418d816b0abe16740bd81570da11d7e0048015001e001c00980110ab2156c2ae85570a3a14b400b81e5061a0c9402482c505860ecc14a874503c20b6c0ec8753061216fc2eb85cb0b7a0c8418e83a5050e0e5c13c822906ae0d74185823106ca1454289823906d609041b8831104920ddc128838504ce09bc1c7827706360e542af8285073a0e8c14983b1053e0adc3af875707fe0c54295859d0d721b440b5817b02ad1d5e00881e5005e00ec01e82ed0e8a0b6c0ec868b0d0a11fc17582df07ce10cc189830f063e14942c7858d0b221c8437b814b02a204923a9c009002a001c00980050022156c2ab8555092a125c253851d003e079401e804b06060c34176849109260ee41dd82f905fa079c0f4832b03d607bc0f9833903f20804104821104321d140ef81e105b607643a88269069a089c1ad822f046e08fc123824f04b2098c3a9831d0eae0c04199833b03f6080c105821304360d3c114835d04621d5430384830b6e1d6418c838704a6092c121823b06d608cc188835f06ae1d3c18581f1065e145428b851303da0bfc19683cb07f20ca43ae82cd0a1e18ec17d808d07ca030405c86848ebb00540078495092e14b400b82c50d7a04e40bf8151034604640cc86bf0b821b6a3acc009002a000c0078007002600442ae8563094e14742968017004e0794022832500920b1416183b3052a1d140f082db03b21d44134825f04aa093412285c70b9217642a485c50b860c841d28287072e09e43ac875d0d7a04e40da8151038a04a409681a90e1a1c1c38d82f50a5e14c416a85230abe1d3411d836d04860dcc188824b0626094c23f83ed04ba099c1378277072a0a141d1829307620a7c15882c10cca12f4354474d800e004c00885570a3a005c0f2804b061a0b143a282db03b208cc1b2835f061e08ac1ab83d106a20c2c10e8513042a1b0c1068305040a0d0a3acc007002600142ab8495092e147400f803d00960c34176849109260ee41dd82f905fa079c0f4832b03d61d140ef82cd0eb208ec1b5823306220d7c1ab874f061607c4197850f03da0bfc19683cb07f20ca431d82fb011a0f9406080b90d091d6600380130ab214b4192874503c21d44134825f04aa0934121837304960de4129825d04ce09bc1c7827706360e5414283a305260ec414f82b70ebe1c1c094818702a2068c0a2819d0eb21d3418a852b0b3a1c123acc1e5005e00f4176874505b60764345868508fe0b7c18985250de11d3600380130aae125424b851d00960c34248849305f20bf40f381e9065607ac3a8826904be0954126824507fe0ff418882ff06da0cbc119835f0e991d7e01e82ed0ea209a412f8255049a09142978531062611fc345868707f60fac188830f06da0d923aac0090006001c00980050ab6157400f804b0922124c1dc83bb0e8a077c3aa82cd0e961d7c352875900ce044c1428089022a0e54037810b04ee18e413783cb0c76099c1fc825d0622094c1b5824b04851d5600380130022155c2b184a70a3a14b400b81e500960c34162874503c20b6c0ec875d0d7a04e40bf81b502a2068c0e28117023204b40cc81a90eaa0a141ca874904ee1c6c137855f04ce0974129824b048608ec119836506be08ac1ab83510616087428b8513042a1b6c10685090a0e081435583430a5e0c3c1e886c306091d560048015001e001c009855d092a125c19280490eb21afc30485d7064e0c841db83a307620a4a3acc009002a001c009855d064a012430585d9064e0c841db83a307620a4a3aec0150006003c00380130aae155424a8497094e1474296801700960c0c18682c50922124c17c82fd03ce07a419581eb0e8a077c0f0875104d2097c12a824d048a08f411a83610a2a13dc27c830b0d6e0d641ab813906a20d7c0a8821d04660d9c0948215047608341218205049607f41a18253067a0c141c3833507a20cbc18782ff0a5e128418c85c90b8a1c1a3abc009002a000c0078007002615642ab851d0a5a005c00f81e5007600f4186832500920b14176874503be078416d81d9099e13fc2a3875706160d541ae823104720904124825104b609943ae84f709f21d643af82cd0d6e04e40a8811b025204cc3aa873b064e17842c985dd076e0c6c38683b1071a0bac2a8829304ee0a341ca8287050a0e5c3a38279056e0e3c133825d070a094c18c824b08d2090c1b8868d06d60c4c1f683108eb3)) (q (ReplayFast.packedGroup 5 0x7c0f2803b007a012c181830d05da124424982f905fa079c0f4832b03d607bc3a281e105b607643a983090b7e152427f830106660cec0fd82030416084c10d8221044e0d6c1178237047e091c127825904c61d443aa875f06161454289875d059a1d2c352806701360224060807f016e1a14345840505d61a0a3afc009002a000c00780070026156c2ae85570aaa125424b84a70a3a012c181830d064a0124248849305f20bf40f381e9065607ac0f78753061218242eb85cb0a9213fc190831d06020ccc19d81fb0406082c109821b04421d4419383b707620a4c1d18285072a09dc137826704ba094c1258243047608cc1af835506ae0d741118231043a08e410a8241041a0924102825103fa0e1419e8319066a128419782fe8eab002400a8003001e001c009855b0aba012c19280490922124c3a983090c12175c2e5854906420c743a88327076e0ec414983a3050a0e5413b826f04ce0974129824b048611a418c86a50eaa044c31c811502151d4600480150006003c00380130ab6155c2aa8495092e129c28e801f00960c0c186849109260be417e81e703d20cac0f581ef0ea209a43a983090b96152427f831d06020ccc19d81fb0406082c109821b0442089c1ad822f046e08fc123824f0b6e0c641c1838704ca094c136824b04ea090c1c9823b04660d7c3af82cd0eb20c2c1aa835706ba088c118821d06d60854188820d0eae08141fc81fd05fe0cf419a832e8eb30054001800f002207943a281e105b607643a983090b7e152427f85150a261d723abc009002a000c0078007002600442ab85550ac6125424b84a70a3a14b400b81e5007600f40258303061a0b14176849109260be417e81e703d20cac0f581ef0e8a077c0f082db03b21d4c18486090bae152427f830106660cec0fd82030416084c10d8221043a0d2410a820d040a07f41a1833d066a07c419781ed05fe0cb41f0832905f6137426687570a2a168427b84fd09f20c2c35b8307060a0d5409c817f090a0f441ae815103460d94094812b02620644187872f0d6614bc294870b05d61c523abc009002a000c0078007002600142ad855d0aae155424a8497094e14742968017005e00f40258303061a0c9402482c505da124424983b9079a0b0c17c82fd0766079c14a81e9065607ac0f78753061216fc2eb85cb0a9213fc190831d06020e94199833b03f6080c10582130436088435e875d02fe0c2c0d1835503220d74359823105be08e41208371049209441c2826704de09dc1ca8285073a0e8c14983b1053e0abc15b86630d1a10ec23f831f0b060c4a3afc009002a000c00780070026001400885590ab6) (ReplayFast.packedGroup 0 0x480150006003c00380130022156c2ae85570aaa125424b84a70a3a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x1000000001801000000000001200008910000082014000010400800041000248 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000001801000000000001200008910000082014000010400800041000248 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3505c9)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x800000000000000000000000000000008000000000000000000000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000000000000000000000000000008000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x155424a8497094e005c0f2800d00960c0c162849109260ee41dd82f905fa079c0f4832b03d61d3c0ef81e105b60f1c0ec875f04520d54111830b043a144c2878215041a08140fe8343067a0cd40f8832f03da0bfc19683cb065218ec17d808d01f20f0c1e080c1020e0c1405180ef09d6134431986c3097205b4320817b0ada054c0aa86ad0d951d86000800b000e004c00285570aaa125424b84a70a3a00f40258303061a0bb4248849307720eec17c82fd03ce07a419581eb0e9e077c3af822706b608bc3b0824104720da4118831106ba08a4111821d042a083410281fd067a0cd419782ff07960fe4344863b017203040464761800e004c0088559002e00f418c8325058a0bb43a48269070e094c3a781e104920ddc128838504ce09bc1c7827706360e542af828507460a4c1d8829f056e1a2420183150b3a14ac36886b902ae05ec0b547598002002c0038013000a00442ab8555092a125c253851d002e07940258303061a0c6419282c50922124c1dc83bb079a0be417e81e703d20cac0f5874904d20e1c129824b04861d3c0ef82db03b21d7c3aa8223043a0854106820503fa0d0c19e833503e20cbc0f682ff065a0f2c19487590d7a05fc0d1819103321d14185835506ba08c411c836b04820dc4188824907f209441c2826704de09dc1ca8285073a0e8c14983b1053e0a8c157863b0cc610241f0843b0ec20bec18f831309ba13342c186b28e8b00440f2874f05b6076428986da8ec30004002801b00960c641928049077210ac3b08241049209441c2826704de09dc1ca828507460a4c1d8829f076e0a84193874507a60f841e182c90c651d86000800b000e004c2ab851d061a1d7c113835b045e08e41b4823106220d741fc875d07c21d423acc0010016001c00980110aae147400b81e500960c3418c832500920b143a48269070e094c125824304761d3c0ef81e105b607643af851509ee13e418586b7060a0d540bf83d107820d740d182fb04620d940c884dd099a08e41b5830f0d6609041b883110a5209241fc831304a210ac3a883850812099c3ac826f064e09dc1db839507620a1414983a28ebf00040058003001e001c0098555092a125c253804b0606124424982f905fa079c0f4832b03d607bc0f9833903f208041048211043208841a6821b0612084c27f820b0602080c19981fb06751d76000800b002a000c0078007002600442aa8495092e129c00b81e500960c0c162849109260be417e81e703d20cac0f581ef0e9e0b6c0ec86bd027205fc0a881a3023206643ad85bf0b8213fc1808333066a0cec0f881fb03da080c196820b0652084c17d821b09ba088436d835506151d6e000800b001e001c00980110aaa125424b84a703ca012c181849109260be417e81e703d20cac0f581ef03e60ce40fc82010412084410c874f03c20b6c0ec83090d7e0d341aa830b0a2e144c28c86da8eb300040058009002a003c0038013002215642ab8555092a125c253851d002e07940258303061a0c64162849109260be417e81e703d20cac0f581ef03e60ce40fc82010412084410c874f03c20b6c0ec86070e8a0c243a9834d0ad60c6c1c78267070a09441248241047208c41ae822906aa0d3c18583470a2a145c28987570d7a04e40bf8151034604640cc86bf0a321b6a3a2c00100160054001800f000e004c00885570aaa125424b84a70a3a005c0f2804b06060c3418c82c50922124c17c82fd03ce07a419581eb03de1d3c0f082db03b216fc2e084ff0b7a0c04199833b03f6080c1058213043608843aa8223043a0d2410a820d040a07f419e833503e207b4196832905f6137426687570e8a0e8c142839504ee09bc133838504a20924120823904620d741aa830b0a2a1b6c35e8199034605fa3a2c017008a0c9402482c505860ecc3a781e105260eac1d8829f05620b043a286a909120bd42428323060e168436b86bd0242054409c4745802e009c0f282c50e9e078416d81d9097a11f43a2830705aa13f427986ab0d7a045c0a881388eaf00743a781df03c213c4165830708fa121420b86a901ca039c064864d09c2192a3aac0010016001c00980110aae147400b81e5061a0c64162874904d20e1c129824b048608ec119835f0e9e078416d81d904520d5c1ae830b0462145428982390db609040cc824906ee068c1bf817f0d7a1aec296852b062e0fdc18a47538002002c00a800f092a125c00b82c50e9e077c0f0873b026607540a881d70272072c35f84a30d7a13dc35b47518002002400380130ab6157401e804b05da0ee41dd863b00de023404480c100ce02e4352847f0d111d3e0ee81da8e93001c00985590ab61574192804905860ecc14a874904f609c41c88279063615ac2c9831d06420e5c1d282868e9b00040058009002a000c0078007002615742ab8555094e1474181830d06320c9402482c307660a542eb84ff06420c041d28335050e0cf41cb81fd04f20814138820d04d208541c3821d04a6088c125822904860d741b582308e9700040058011092a125c025849109260c243a0834f099e128c1ab830b0a26145428b85110a321b6c360814102a2046a3a4c0070026156c2ae832500920b0c1d98295051e0a241408399050e0c741d2859506411d1e000800b000e004c2ad85570056012c24882d90cb51d1601682dd0cc9) (ReplayFast.packedGroup 6 0xcec0fd82030416084c10d876d0b821d042a6874a8edb00040058003001e001c00980110aae147418683190e9209a41c382530496090c11d823306be1d3c0f0876d09fe0c241a783570eaa145c185476d8002002c00a800f000e004c2aa8495092e129c02583030922124c1808741066a16fc19e875503fa088c102821d042a08323b0c0010016002400a8003001e001c009855b0aae155424a8497094e14740258303061a0c64192849109260be417e81e703d20cac0f5874904d20e1c129824b048608ec119835f0456089410f8217041e081c0ff833f0ec209041248251070a099c3b2829307620a7c151875b05fe1db419785cb09fe0c74180874d066e0cd41888331067a0f940f681fd065a0814194820d05f60854287821d06160d5c111475b8002001402583b907761d3c0ef83cb0c751d9614682870ec91d86000800b000e004c2ab8555092a125c253851d00960c0c186849109260be417e81e70ebe089c1ad822f04720da4118831106ba0f94114835504460c2c10e850f0a22085417d8301041a0ca4102832d03fa07b419e833503e11d9600380130ab2156c2ae826f0eca09dc19083a3050a09fc1ca8279063a0e3c2b5831a8eb30004005800f000e004c0028557092a125c28e8017003e0c3418c82c50e9209a41c382530496090c3a781df03c21d7c113835b045e1d6418487610eb60b343b683cb0ed6100c1fc831106d20dac120823106ee0d7418a83550a560c2c35c851102721afc0a881188ed700040058007002615642ad855d0aae1474025830d06320c941dc83bb079a1d7c113835b045e1dac31d8751064201bc07c82a30112041c14f805b01e60ec43a382930cba0e8c188828506d209fc1208279049209441c2826704de0e3c13b831b072a15ac18e476d8002002c00780070026155c2aa8495092e129c28e81e500960c0c18683190922124c17c82fd03ce07a419581eb0e9209a41c382530496090c11d823306be1d3c0f082db03b20bfc3a0832f0a9607d43a5833b043607ec109820b04051dae000800b000e004c00285570a3a012c1868319064a0ee41dd83cd0e9e077c3af822706b608bc1e5863b0ea201bc07c82a30112041c14f805b01e60ec43a382930cba0a34188828706d21d94120826704920e14128475b8002002c007800700260014008855d0aae155424a8497094e147400b81e5007a012c181830d06320c9402482c505da124424983b907760b0c17c82fd0766079c0f4832b03d61d24134838704a6092c121823b04660d7c3a781df05b6076435e813902d605fc0a8817b0346046408d815902ba057c0c881990d7e1d6c267835d04620d9411c836b04820c44124837704a20dfc1c282670ed60c2c1ab834f0436084c105820303f60cec0fa81f1065e07b417f832d07960fe419487130eda0c842c98765050e1d8c146857f05260eac1d88767053e0a8c31d83e10ed20bea3b6c00700260794192804905860ecc14a874f03c20b6c0ec83a5050e1d943b6856b0ea617e436085ff062e0fdc1fa8315061e14ac2b0859d0e051db60008007002600140088559002e0794025832500920b141dc83bb079a0b0c1d9874f05b6076418d838f04f209fc142839d07460a4c1d583b10ece0a7c15182af0c76198c1f0843b05f60c7c26e85810d651dae00881e50e9e078416d81d90a2e14643a24769802e0b142c086b28ecf0004005851d001a012c1e6874f03c20c3c37283f308a20c54191852b0b621c0a3b0c0010016001c0098005002215642ad855d0aae155424a8497094e147400b81e500960c0c1868319058a124424982f905fa079c0f4832b03d607bc0f9833903f2080410482110e9209a41c382530496090c11d823306be1d3c0ef81e105b607643af851509ea13dc27e84f906160d541ab835d069e08c41b2821b068e08e41b58213060e0904188820b082e0924101825103f60d041c2833b060a099c0fa8333078a0f441e0826f03e20cbc180830f04ee07b417f84cf065a0fe419482fb094a137435b817f0346064435985810ec61d94190876104fe0e5413c831d071e15ac18d47618ec20a123b2c007002615642ad85930b2a0c6c18e838f072e09e23b1c001000a012c192804907720f3416183b3052a0a3c143839f051a0c7c149843b0762198c157829e8ec30014025832500920b0c1d982950e9e077c1e383a507460e74149831f076210dc14f82a50c7d1d66000800b00120054001800f000e004c002855b0aba155c2aa8495092e129c28e801f00960c0c1868319064a0124248849307720eec16182f905fa0ecc0f3829503d20cac0f581ef0e9209a41c382530496090c11d823306be1d3c0ef81e10ebe16fc2e086090bae172c27f85bd0b760c8418e8301074a0ccc143833b072e09e43ac82cd0ec21454185835506ae0d741118231043a08e41b5821504820c441068249040a09440fe8385067a099c19a826f065e09dc17f839507960fe4142863b07460a8c149829f07611d86000800b0006001c00980050022155c28e804b061a0c6419280490922124c1dc83bb079a1d24134838704a6092c121876108261d8c1ae823104720dac1208311049209441c2826704de09dc1ca828507460a4c1d8829f076e0a8c15783270cba198c23f8747095a03c431d810701ee18e23b1c0010016001c00980050022)) (q (ReplayFast.packedGroup 5 0x125424b84a70a3a012c181830d0632124424983b9079a0be417e81e703d20cac0f5874904d20e1c129824b048608ec119835f045608943ac84a306021d3c17f86390e820cbc02880f7021618242e583350112041c08a831d067a01ec07881130e9a07f43528311040a120c106821506961d5c209840b08fe1d1c32e474f8002002c0048015000e004c00285570aaa125424b84a70a3a012c181830d0632124424982f905fa079c0f4832b03d607bc3a48269070e094c12582430e9e077c3ac84a306020ccc19d81fb0406082c109821b07961db41fc875f062218241b5830904620d3c1ae82288edb007c3b682cd0ec21daa3afc0010016001c00985570aaa125424b84a70a3a012c181830d06320c94024849109260be417e81e703d20cac0f581ef0e9209a41c382530496090c3af822706b608bc3ac84a306020ccc19d81fb0406082c109841307f20c441b4836b048208c4124835d04a208a41c2822304ce0d243b2829307620edc19384830ead1db6000800b000e004c0028555092a125c253804b0606124424982f905fa079c0f4832b03d607bc3a781df0eb2128c1808333067607ec101820b04261db43aa83cb06921d6c3ae8745082610243b5475d8002002c00780070026155c2aa8495092e129c28e801700960c0c1868319058a124424982f905fa079c0f4832b03d607bc3a48269070e094c1258243047608cc1af874f03c21d64251852d06020ccc19d81fb0406082c109821b06121afc1a7811904520d5c0a8835d061604e4118851504721aec120852b04920ddc18a837f07ee0c5a3a2c009002a003c18c832500921d642df85c10c121d141c282670eca0a4c1d883b7064e120c3ab47458002002c00380130aae147400b830d058a1d3c0f0875f044e0d6c1178237047e091c3ac852d04a20df41248375062e09041fb8239062a08c4295835d06aa0c2c28a87450d7606640d1817e8eb7002400a80070026156c2ae8759081610041f7875b00de022403386a50c0e120c3ab47558002002c00a800f000e004c2ab851d061a0c643a48269070e094c1258243047608cc1af822b04460d4418485bf0b821d523acc0010016001c00985570aaa129c28e8303061a0c64192874f03c21d7c113835b045e1d6420083ef0ec21db43ad82a3053e0ec4149876504ce0e141288249048208e41b4823106220d741f2822906aa088c185821d0a2a08543ae820d067a08140fe476d8002002c00a800f000e004c2ab8555092a125c253851d03ca012c181830d0632124424982f905fa079c0f4832b03d61d24134838704a6092c121823b04660d7c3a781e105b6076417f832f03ea) (ReplayFast.packedGroup 0 0x800b0012005400180070026156c2ae85570aaa)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x1000000005001000000000001200008110000082060000010400800041000240 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000005001000000000001200008110000082060000010400800041000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0xd5c1ac835f06a208cc1b3821d04760db410a824306e60c44106824b040a094c0fe825d067a099c0fb826f071e0cc413b831b03da0e541968285073a0ca41d1829307620a7c15786610cba15b421d83f105be0fb41f2831f061e0c4c17d857f0c0616342fe84a50e421b040a5815102351d3e008801703ca0b143a281e105b6076428a85170a26144436d86bd0332068c0bf474d8002002c001800f000e004c00884a1093e12742ab85550ac6125424b84a70a3a005c0f2804b05f20bf417f8303061a079c0f4832b03d60cbc162874503c20b6c0ec874704d2097c12a824d048a08f411a836106021afc19a83370232064c19e833102a2068c0fe834503da04ec0a08189040a0cb438d820d0652157c10a821d06a208ac1ac835f06160d9c28a85170a2617ec36d850f05f60f041e78305061e159c362474b8002002c00480150006003c0038013000a0044250849f093a11a423285590aae15542db8495092e129c28e801703ca00bc02582f905fa0bfc181830d064a079c0f4832b03d60cbc02482c507720f343a282db03b20c9c1db83b105260e8c142839504ee09bc133825d04a6092c121823b04660d7c3a584ff06020cd419e81fd040a083410a821d044608a41ab835d061608c41b2851304720dac120837106220924128825b04ca09b41c6827506360e4c141839b07420a441d783b5055e198432e856d08760fc416f83ed063e0c3c18985270b1a164439086ed0342068c0c2474b8002002c00a8003001e001c00984a1093e12742aa8495092e129c00b82f905fa0bfc18181e703d20cac0f5832f03ea0cec0fd82030416084c10d82c50e8a0784184873b069e04cc0ea835702a2075c18581390396145435f84a30a221af23a4c0010016002400a8003001e001c00984a1093e127423484650ab2155c2aa85b7092a125c253851d002e0794017804b05f20bf417f8303061a0c940f381e9065607ac19781f5067607ec101820b0426086c02482c507720f343a281e105b607642ea860d0b9615ac2e8832706120c6c1db834f076208a4149835d074608c4142823904fe090413c8249071e0944133825b04ba0994129838d049609dc121837104fa08ec1b5828304660d9418883a106be0a441158357075e0d4418583b5043a145415782150cba08341f882df07da0814187831303fa149c292833d0de60cd4092830102a2128c28881390d791d1e0048015000e004c2ad855d0b6e0c94024827104f209fc1428747063a18342ca832706420edc1d183b105251d1e00380130ab21574192804905860ecc14a828f05120e641cb827b050e0e441d2831b0b260c823a2c1dd03b5) (ReplayFast.packedGroup 3 0x175c2c98595064e0c2418d831d076e0d3c1d88293051a0a1c1cb8279071e099c12e82530496090c11d823306be08ac1ab83510616087410a820d040a07f419e83350602128c28c874e8e8f00040058009002a000c00780070026001400884a1093e127423484650ab2156c2ae85570aaa125424b84a70a3a0794017804b05f20bf417f8303061a0c940f381e9065607ac19781f5067607ec101820b0426086c02483b9079a0b0c1d982950e8a0b6c0ec874704d2097c12a824d048a08f411a8361045a0c841d282870e920c741cb82790e961824184834f06a6087c10b820f040e07fc19f874d099e128c2fc874f0616)) (q (ReplayFast.packedGroup 1 0x155c2aa85b7092a125c253851d03ca0be417e82ff06060c3419281e703d20cac0f5832f03ea0cec0fd82030416084c10d80490e8a0b6c0ec87470c1e) (ReplayFast.packedGroup 0 0x2002c00480150006003c00380130942127c24e85590ab6)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x10000000050010000000000012000080100000820a0000010400000041000200 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000050010000000000012000080100000820a0000010400000041000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x9dc1ca828507460a4c1d583b106460a7c22c82a50c7d1d3e000800b00120054001800f000e004c008855b0aba155c2aa8495092e129c28e85470a92182c2ec85cd002e00940f2804b06020c0c184830d063a0c841928049058a124424982c305f20bf41d981e7052a07a41d2832b050e07ac1cb81ef04f20ccc138833b04d207ec12f820304aa082c109821b069e08a41ae8231047209043a281e105b607643a7840d07ee1d441bb837904a6090c12e823b04ce08cc137835f04ee08ac1ab839506a20c2c14283490a2e144c1d1829307620a7c1db82c1064e120c24386a905a611f436d8307033213c40d1817f0d791d46000800b0012005400380130ac6129c28e85d90b9a005c162874503c20c5429586bb027205ac0a8817b025a05743a5871a8e9b00040058003001e001c0098555092a125c25385470a92012c18083030612124424982f905fa079c0f4832b03d607bc199833b03f6080c105821304360d3c115835706a20c2c10e850f042a0bec1068329040a0cb40fe81ed067a0cd40f8474f8002002c00480150006003c00380130ab615742ab8555092a125c253851d0a8e152430585d90b9a005c025830106060c24186831d06420c9402482c50922124c1dc83bb05860be417e83b303ce0a540f483a506560a1c0f5839703de09e41998271067609a40fd825f0406082c109821b069e08a41ae823104720904124874503c21d3c35e86bb09e214b4295831706fe0e0412e824b06ee099c121831504de08ec201827704660e541af828504560e8c1a8829306920ec4183829f076e0a8c16083270c76120c23e848508121aa23a7c0010016002400a8007002600442b184a70a3a17642e6874503c204e40b5817f036a07240a8817b034607140eb8129025a04c40ae8191033206a40d781d30e36157c3a7852d0e991d3e000800b00120054001800f000e004c008855b0aba155c2aa8563092a125c253851d0a8e152430585d90b9a0794022804b06020c0c184830d063a0c8419280490922124c16182f905fa0ecc0f3829503d20e94195828703d60e5c0f78279066609c419d826903f6097c101820b0426086c1a7822906ba08c411c824104921d140f082db03b20c5c1bf838104ba092c1bb826704861d2c137823b07e6114c13b823306ca0e541af830f050a0d5c1d1830b0756145c28983230db616cc2d5851b0e620bd4396474d8002002c00480150006003c00380130ab615742ab8555092a125c253851d0a8e15242e485c50c1617642e6802700960c041818309061a0c7419083250092124424982c305f20bf41d981e7052a07a41d2832b050e07ac1cb81ef04f20ccc138833b04d207ec12f820304aa082c1268213048a086c1a7822906ba08c411c82410492094412d826504da09d41c9828307421c1c297853105aa147c291874d0e9e1d2c1f98453061e0c8c1b283a904760db41d8837306220a7c1db831305620c9c1f6842b08fe19923a5c74503c21d2c2ce83148e9f00040058009002a000c00780070026156c2ae85570aaa125424b84a70a3a151c2a485d90b9a012c180830306120c3418e8321064a0124248849305860be417e83b303ce0a540f483a506560a1c0f5839703de09e41998271067609a40fd825f04060954105821304360d3c114835d046208e4120837706f2094c121825d0476099c1b2826f061e09dc228839506460a141d583a28e9b00040058009002a000c0078007002600442ad855d0aae155424a8497094e14742a385490bb2173400b81e500960c041818309061a0c74190832500920b14248849305860be417e83b303ce0a540f483a506560a1c0f5839703de09e41998271067609a40fd825f04060954105821304360d3c3a281e105b607642d9874d061e0fcc1e8874b06f2090c11d823306be08ac1ab83510616087428982150d860834182820506851d36000800b00120054001800f000e004c008855b0aba155c2aa8495092e129c28e85470a9217642e6801703ca00f4025830106060c24186831d06420c9402482c505da124424982c305f20bf41d981e7052a07a41d2832b050e07ac1cb81ef04f20ccc138833b04d207ec12f820304aa082c1268213048a086c11e834f04520d743a281e105b607641b2836704760db41af8373062208ac1ab831306a20c2c1f6821d0a2e144c10a86dd041a186c10286fd03fa1acc19e82fb066a0ca40f881ed06591d2e00a800f0b8e17143a281e1062a14ac38247498002002c00480150006003c0038013002215642ad855d0aae155424a8497094e14742a385490bb2173400b81e500960c041818309061a0c74190832500920b14248849305860be417e83b303ce0a540f483a506560a1c0f5839704f209c4134825f04aa0934122823d046a0d841168353043e085c107820703fe0cfc19b874503c20b6c0ec832f06620cd40f6833d065a07f41a28329040a0bec10684dd042a08741a8822b06b20d7c185823306ce143c28a823b0486092c1bc825307020974133826f071e09dc18d8395050a0e8c1d58749062e1d1c296830f0d7a11441e881b506460c140e284d10b5206a43634749802a003c2e385c5002e0b143a281e107ee115418a83230b6214ac38286bb02ba05ec0b54747802a003c2e485c5002e0b1418b852d0a5e1af4383813902a204a23a2c1dd03b5) (ReplayFast.packedGroup 5 0xfe431d806f011a03e404480c1020e016c05180f30c6619741e9865a8eab00040058009002a000c007800700260014008855b0aba155c2aa8495092e129c28e85470a9217242e2860b0bb217340f2804500960c041818309061a0c7419083250092124424983b907760f3416182f905fa0ecc0f3829503d20e94195828703d60e5c0f78279066609c419d826903f6097c10182550416084c10d834f04520d74118823904821d140ef81e105b607643a987550ea20ddc1bc82530702090c12e823b06d6099c119831104de0d7c13b822b06ae0e541a8830b050a0e7410e85170a260e8c10a8293075608341d88205053e0edc0fe82a3055e0b04193833d09060cd419782ff07960fe431d840907de0f84331874f087612f418f86a909120bd42438323062e186c296870d0dba04a40a881408eab00040058009002a000c00780070026001400885590ab615742ab8555092a125c253851d0a8e15242ec85cd03ca012c180830306120c3418e8321064a0124248849307720eec1e682c305f20bf41d981e7052a07a41d2832b050e07ac1cb81ef04f20ccc19d81fb0406082c109821b069e08a41ae823104720904124874503be078416d81d90ea6100c1fb83f308a61d5411d836b04660d94188835f061e08ac1ab874706a20c2c1bf821d0a2e144c12e821504ce0834137838f040a09dc18d81fd072a0cf4142839d066a0e8c197829307560bfc1d8832307960a7c2d985ab05460abc31d83ef0cc610ec18f861b0dba1ccc0cc81a303191d56000800b00120054001800f000e004c008855b0aba155c2aa8495092e129c28e85470a9217242e2860b0bb2173400b802503ca0114025830106060c24186831d06420c9402482c50922124c16182f905fa0ecc0f3829503d20e94195828703d60e5c0f78279066609c419d826903f6097c1018255041609341098245043608f41a7874503c20b6c0ec875304860dcc1258253070209743a3831704ce0c3c296826f06ce1af413b835f027205fc1ca835702a2068c142830b025206641d185170a261c3438386db05260bd429882d307620c4c14f83b708560b04193847f0d511d4e000800b00120054001800f000e004c002855b0aba155c2aa8495092e129c28e85470a9217642e6804b06020c0c184830d063a0c8419280490922124c16182f905fa0ecc0f3829503d20e94195828703d60e5c0f78279066609c419d826903f6097c1018255041609341098245043608f41a7823506c21d140ef81e1078e14542d084f909fa13d4185835706b20d7c1a88233043a0d2411d8215060e090c106841704960814129834304ba0c1413383c504de)) (q (ReplayFast.packedGroup 4 0x5723a7c0010016002400a8007002600142ad855d0aae14742ec85cd003e012c186831d06420c9402483b907760b0c1d98295074a0a1c1cb827904e209a412f8255049a09143a281df0eaa0b343a882430496094c12e826704de09dc1ca828507460a4c1d8829f05461d341af823306da0c441e583f90c751d36000800b00120054001800f000e004c00280110ab2156c2ae8555092a125c25385470a9217642e68017003e0794025830106060c2418e8321064a0124162849109260ee41dd82c305f20bf41d981e7052a07a41d2832b050e07ac1cb81ef04f20ccc138833b04d207ec12f820304aa082c109821b069e1d140ef81e105b607643a98755059a1d44121824b06f2094c12e826704de0e3c13b831b072a157c14283a305260ec414f82a304560d5c3a6835106160f0410e8513042a083410281fd06860cf4182833509a21b0c197816d05fe05ec1e5815d0c76100c3a547518002002c00a8003001e001c00980050ab6155c2aa8495092e129c28e85470a92170c00d801f00960c041818309061a124424983b907760f3417c82fd03ce07a419581eb03de0ccc19d81fb0406082c109821b069e08a41ae82310e8a077c3aa82cd04760dac119831106be08ac3a6835107860f94164821d042a083410281fd067a0cd419782ff0796) (q (ReplayFast.packedGroup 3 0x2c00480150006003c0038013000a00442ac855b0aba155c2aa8495092e129c28e85470a92170c2ec85cd002e006c00f81e500960c041818309061a0c74190832500920b14248849307720f3416182f905fa0ecc0f3829503d20e94195828703d60e5c13c827104d2097c12a824d048a08f411a8361045a0d4c10f8217041e081c3a281e105b607643a98755059a1d44121824b06f2094c12e826704de0e3c13b831b072a157c14283a305260ec414f82a1055e1d341af823306da0c443a782ff0c720cbc3a480f7066a0f0c16483c107ca041c19e863301e20d141e9865b060a197426f84d10d86100c0b6874b02f6) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x1000000009001000000000001200008110000082060000010400800041000200 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000009001000000000001200008110000082060000010400800041000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18545001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x8000000000000000000000000000000080000000000000000000000 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x156c2ae85570aaa125424b84a70a3a005c00f81e5005e00f40258303061a0c541928049058a0bb4248849305860be417e83b303ce0a540f4828f06560a240f581ef0e8a078416d81d90ebe089c1ad822f046e08fc1ba825104b6099413682750b7e170430485d70b96152427f8321063a0c041d2839907260ccc143827b05060cec3a383a103f609a4148820304be0ebc105825504260de410d8243047608cc1af822b044a087c10b820f040e07fc19f83370e9611a423585b709421d2419382ff059a0ed41978331056e1d3c0f6868d06ae0cb416f83e306160ca417d85150a26133435986db034e07140dc474b8002002c0038013000a00442ab8495092e147400b801f03ca00bc01e804b061a0c541928049058a0bb4248849307720eec17c82fd03ce07a419581eb0e8a077c0f082db078e07643af822706b608bc11b823f06ea09443a5831904ce0e1c137825304ee0ddc1ca824106de0a141ce823906d20e8c118831105260d741d8822906aa0a7c1db874f06160a8c15382a9055a0abc15b832703e20cbc28a8513090607b417f832d07960fe4194863b059a0f8436d82fb037213340e28751034e12ec25c86b30c820b7c21d868d063e11fc2c183128ebf00040058003001e001c0098555092a125c253804b0606124424982f905fa079c0f4832b03d607bc0f9833903f208041048211043208841a6821b0612084c27f820b0602080c19981fb06751d46000800b002a003c0038013000a155c2aa8495092e129c28e8017005e00f40258303061a0c5416282ed0922124c1dc83cd05f20bf40f381e9065607ac0f7874503c20e541ce875104a60ddc120823904620d74114875d06020ccc19d81fb0406082c109821b04420d3c113835506120d6c18585bf0b8208bc28a850f0db608dc1b481b906de0c440e283f9034e1acc16f868d0cc611fc21d83130b060c7a3aec0010016000c0078007002600442ab8555092a125c253851d002e0794017803b007a012c181830d058a0bb4248849305f20bf40f381e9065607ac0f781f3067207e41008209042208643a281e105b6076425184ff094a0c241a6822706aa0d6c185822f0a2a145c28c83690db60c440a081b907f205440e2811b034e1b0435982eb05be1a323adc0010016000c00780070026155424a8497094e012c181849109260be417e81e703d20cac0f581ef0a8e1524180830906660d3c19d821b03f6084c10582028ea300040058009002a000c00780070026001400885570aaa125424b84a70a3a00f40258303061a0c54176849109260ee41e682f905fa079c0f4832b03d607bc3a8838706120c642e485470b860c04199833b03f6080c105821304360d3c114835706ba0c2c11883650a1e08e41b5824106e20c441bb83f907021d6434686630902122c25484ab062e190c29f8425083e195c1874759802e079401782c50e8a0b6c0ec82df07ce0fb421986b3061e0c4c18f81370a4e16440a881250df51d4e000800b0012005400380130aba155c2aa84a70a3a0c0c1868315064a012416183b3052a07d419d81fb0406082c109821b0e9e08a41ae8231047209041bb825304ba099c13782770ea616dc3ab8321074a0a1c140827b0e8e09a412f838704aa0c641bc874d048608ac11d823306bd1d5e0048015000e004c2ac855b064a012416183b3052a0a3c14485d90b26165418c831b063a0e1c1cc826904f60e423a9c009002a001c00985590ab61574192804905860ecc14a828f05121d5418e8399072a09ec14287530642183c2c9832706360edc1c783b104f20a4c1cb828d050d1d4e0048015000600f4192804905da0b0c1d98295074a0e8c14382930e8e0ec4134829f076e0e1c15a82b7064e182c18c846908d6119c3a9868c8eab002400a8007002615642ae8325009218342ca856b064e0c8418d83b7071e0ec413c829304fe0e8c14247538012005400380130ab21574192804905860ecc14a828f05120e641ca827b050a1d4c190860f0b260c9c18d83b7071e0ec413c8293072e0a341434753862a0c9402482c307660a541d283a3050e0eac3a3826904be09541c08379048608ec1b5836506220f9c187853f0b460c5c19184630cf91d4600480150006003c00380130ab61574192804905860ecc14a828f051218242eb85cb0a920c8418e83a507320e54143827b050a1d1c1d1826905260e1c1d88319076e16dc193474f8002002c001800f000e004c2aa84a70606088c1a7821d0612085427f820d0602081419a81fd06791d36000800b0006003c00380130aaa129c18185470a920c04184833506a20cf410e81fd042a0834102474b8002002c001800f000e004c2ab851d061a0c5412e838504a60c641bb854904820c2411c834f04620d741144749801200540018007002615642ad855d007a0c94176846908d616dc34582b7053e0ec4149874906360e3413b827d05061d2c1428395063a18342ca832706420ed41d083af05211d2e0048015000e004c2ae832505160e8c1488321075e183c1da83268e9300040058009002a001c009855b0aba155c28e830d062a0c942b58593063a0c841c983a305060a141d08395052209dc1d7826f076a099c193825d0c12094c1848377069e0904114823904620d723a3c007002615642ad8271072209e418d83970ad60c723a2c1dd03b5) (q (ReplayFast.packedGroup 5 0xc54192804905da124424983b907760f3416182f905fa0ecc0f3829503d20a3c195828903d61d140ef82db03b21d4c3aa84830b9217642e685c30eb60c8418e8229074a0e641ae828704f608c43a3823904d2090412f837704aa094c1bc825d04860dc4133823b06d609bc1198365062209dc1af839504560d5c142839d0e9a0c2c1d181f1065e144c14981ed05fe0ec419683cb07f20a7c19482a305520ab415782b70c760b341f082fb099a1d643a8868d0cba11fc318865b0142030404847558002002c00480150006001c00980050ab615742ab851d00960c3418a832500921244249874503be1d4c35280670226022408a806f00fe042c31c83cb0eaa182c2ec85cd0eb60c9c190831d04520edc1ae83b104620a4c11c83a304820a141bb839504a609dc12e826f04cd1d56000800b001e001c00980110ab615742ab8555092a125c253851d003e07940258303061a0c5419280490922124c1dc83bb05860be417e83b303ce0a5414782890e8a078416d81d90ebe089c1ad822f046e08fc1ba82510e960c243a98319070a099c3aa831d07321d8c13d87430ec209a41c3825306ee090411c836904620c441ae83f904520d5431d834f06160b341f0821b0a2a145c28985fb04261b6c1058141040605440fd811906761afc0fa84cf0eba07c417d81ed065a0ca23a9c0010016002400a8003001e001c00980110ab615742ab8555092a125c253851d003a007c0f2804b06060c3418a83250092124424983b9079a0b0c17c82fd0766079c14a81e9051e0cac14481eb0e8a078416d81d90ebe089c1ad822f046e08fc1ba825104b6099413682750e960c242a284690b6e128423282ff065e07d43a9833b059607ec101820b0426086c1a7874904520b341ae8231047209041bb825304ba099c137875504ee0c741ca8399050a09ec139826b04c2095c1bd8245047a08d41b0874f099e1d84134825f04aa0de4121837104760dac119831106be0d5c18585150a2e144c28c86db0282054408d81330d821d8c190873b074617f4149831307620fb414f82af0cb91d8e0048015000e004c2ac83250092183c2c9832706360edc1c783b104f20a4c1cb828d050d1d8600380130ab21574192804905860ecc14a83910e8e0c6c1438593074a0c823a7c001001600540078007002600442ac85570aaa125424b84a70a3a0794181830d062a1d140f082db03b21d2c18483010d7e0cd408c81cb067a05440eb81fd02820754102820d042a08741a8822b06b20d7c18582330a2a145c289823b0db6090c2fd83790e7609542c9825f06360e44134474b8002002c00480150006003c00380130022) (ReplayFast.packedGroup 4 0x2002c0038013000a00442ac855b0aae155424a8497094e14740f2804b06060c3418a83250922124c1dc83bb05f20bf40f381e9065607ac0f7874503be0b6c0ec875f044e0d6c1178237047e0dd4128874b06121d4c3ad8319070a099c3aa85930b2a1d5c18d831d04a60e3c1bb827904820e5c11c8369050e08c4188828d06ba0a4c114835507620d3c185829f0436144c15182b70426082c10181fb067607d419981f1065e0c040f682ff099e0cb41e583f9065218ec1f0875d05f51d56000800b001200540038013002215742ab8555092a125c253851d002e006c0f2803b001a012c181830d062a0c9402482c50922124c1dc82c305f20bf41d981e7052a07a419581eb03de07cc19c81f904020824108874503be078416d81d90ebe1d2c18487530eaa181c241875b06320c841d28287050209ec3b08269070e094c1bb8241047208c41ae822906aa0d3c185821b068e145428b85130426082c10181fb067607d4199832f06020bfc26784a30a22146436d814102de06640a8817b0346046c08e813302a605540bf86c10e761ad417585d30baa173c27486cd0d9613cc3568307059211f4242875d0d5201fc04480688eb700040058009002a003c0038013000a00442ad855d0aae125424b851d003e079401e804b061a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x1000000002101000000000001200008110000082011000010400800041000240 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000002101000000000001200008110000082011000010400800041000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x124c17c82fd03ce07a419581eb03de07cc19c874503c20b6c0ec8761044e0d6c1178237047e091c127875b0ae215cc2ba876706320e0c3b1826504a209b4124827504820dbc1c9823906d20c4c118831106ba1d941148355061614543b483a30642175c2c9830906360d3c1c6821b04ee084c1ca820b073a080c18f81fb0682161419d83330602146428886db0eb206641e081a3060a06042c386c48ed3001c00980110ab20a141cd8395063e09dc2c7838d06351d9e000800b001200540038013002215642ae85570a3a0c342ec875d064208a41d1835d050a08c41ca823904ee0904137824904ce094412e825b04a60994125826d071a090c13a831b06d60e4c2c7831107361d9418f475b8002002c0048015001e001c00980110ab215742ab851d03ca0c343a282db03b21d6c2e485d90eba0c8411483a306ba0a141188395047209dc120826f0492099c128825d04b6094c132824b04da0e34121837104ea0c6c1b5831307260c44292852707361d9418f857f0b0a16442c687210dee052c0a881248eb700040058007002600442ac855d0aae14740f2830d0e8a078416d81d90ec2089c1ad822f046e08fc123824f06320e0c132826d04ea0e4c3b18251049209041b7823906d20c4c11883110a4a149c1ae822906aa0c2c28a85170a261d943ad8585063e0e6c1ce83a3072a0c8413b8593071a0c6a3adc0010016002400a8007002600442ac855d0aae155424a8497094e147400b81e500960c0c18682c50922124c17c82fd03ce07a419581eb03de07cc19c874503c20b6c0ec8761044e0d6c11782370eb60e8c19085d70b260c2418d834f071a086c13b8213072a082c1ce8203063e07ec1a0833b06660c0428c85110db61d640cc83c103460c140c084eb0b0e1b123adc0010016001c00985570a3a0c343b0822706b608bc11b823f048e093c142875b072a09da3b2c001000a010c02583b9079a0bcc21e842d087610cc33186950126030405d4763800e004c2ae8755070a0c8413383a304de0a141ca82768ec300040058003001e001c0098555092a125c253804b0606124424982f905fa079c0f4832b03d607bc0f9833903f208041048211043208841a6821b0612084c27f820b0602080c19981fb06751d7e000804b064a01241dd83cd05860ecc3a281df05260eac1d88323053e117c15986748ebb00040058003001e001c0098555092a125c253804b0606124424982f905fa079c0f4832b03d607bc2a3854906020c24199834f0676086c0fd82130416080a3adc0010016001c00980110ab2125428e802b03ca1d1416d81d906320e0c132826d071a09d418d839307360c7c2bf85910b1a1c840a581510246049437982d90ddd1d66000800b0012005400380130022155424a8497094e005c0f2804b06060b14248849305f20bf40f381e9065607ac0f781f3067207e41008209042208643a281e105b607642eb8755061209441a6834f04920d5410d836f0616084c18985150a2e144c1058525040607ec19d81f5066607c418081ed0a320cb436d832903720bec0e281a70d651d5e000800b003a012c24982cb0c691d560048015000e004c2ac85d90b260c6418d8385071e099a3a9c00100960eec1e6807f01720224060805f012e1d24338474f8002002c0048015000e004c00885590aba155c2aa8495092e129c28e801703ca00ec01e800d00960c0c186832500920b14176849109260ee416182f905fa0ecc0f3829503d20cac0f581ef03e60ce40fc82010412084410c874503be078416d81d90e9a09a42e985d50c1a17342e585950ad617442e7831906120c8418d8387069a0e94129822704960d6c121822f04761d3c3a98279071e099c1c282510492090411c823106c60d741148355069e0c2c10d85150a2e144c109820b040607ec1a0833b06660c0426784a30a32144436d814102de06640dc815102f6068c0e2811b023a04ac0a9815502fe069c36086cd0d6a0bac26884e9060a1b2c1e883c10d5a0c3c35985290a7e1c623a9c0010016001c009855b0aae012c192804909220ee41dd83cd05860ecc3a281df03c209fc142839d0e960a4c1d583b1053e0edc15782b3056e0ae416083270cea19c4241845f0646169c2d185a10ea6120423f8749062e03341bf80e70492036c120865b04720da41b18311061e0f9c32e47538002002c00380130022155c28e801f03ca00bc01e830d05da1d140f082db03b21a2c34682cd05be1d4418883e708660c3c18f83650afe0d741aa830b0a2e186c36e8727037207140d94751800e004c2b181e50e8a0b6c0ec836906d609041b18249061e0dfc21083dd062e121c35484bf0d1d1d3e000800b000e004c2ab8555092a125c253851d00960c0c186849109260be417e81e703d20cac0f583ff07fa0c4417f836b065e08c40fa835d067608a40fd834f0406086c109820a8e9b001c00985590ab61574192804905860ecc14a827104f21d3418e85950ad60c8418d83a507220a1c140827a8e9b001c00985590aba0c9402482c307660a541478289072e0e64143827b074a0e44190859306351d2e00380130ab6157414683a3050e0c841cb859506391d26000800b000e004c2ae85570062012c24982e10cdd1d1e0008009000600f402582ed07760f34234846b08ce1a2c33880b90182025a3a2c1dd03b5) (ReplayFast.packedGroup 6 0xd6c117836906da090412482510ece1d6418b86070906120424387510d520e1c25f83190eba08a41ae8365061e106c210868e8ea3000400580070026155c28e830d0ec2089c1ad822f04a61d4412582428eb300040058009002a000c0038013002215642ad855d0aae147400f81e500960c3419280490922124c1dc83bb05860ecc14a874503c20b6c0ec874d04d21d84113835b0d4a0c9c089860f0c160454190831902160e941c383850c720a1c12982670c760e5c125826f059a09e4121837104ee0e3c1b58313072a0c6c11883630c020e741ae830f06aa10c4185831f0a2e144c31385fb0b1e1b7c39381b9038a06ca3a5c01f007a0bb43468685059a1d2a3b3c0010016001c00985570a3a0c343a6826904be0dfc1c0838704960c64121875d06d608a4118835c8e9700040058009002a001c00980110ab215742ab851d03ca00fc025830d064a01241e682c307660a543a281e105b607643a682690ec2089c1ad8481064e183c305832106320e941c38385050e094c1338397049609bc13c824306e209dc1c7836b06260e5418d823106c618041ce835d061e0d5420d830b0cae145c28986270bf60bbc21c86df063e06e42c781c503661ca23aac0010016000c0078007002615742ab8555092a125c253851d00960c0c186849109260be417e81e703d20cac0f581ef051a0a1c1cb82790eaa0c841d18285072a09dc137826704ba094c12582430e96096c1c28265063209b42a385490eba1d9c13a8301061208a41c9833306ba0cec118875906d61d94188474b8002002c0048015000e004c2ad855d0aae147401a803d061a0bb43b0822706b608bc11b823f048e093c128837d0492090411c836904620d8c188835d061e0f9c114875d06320e0c132826d04ea0e4c14183a10ed61a9430384830e961a3403f875301120b9420d8487009e0184034867b0d5211f43ab474b80760bac240874a8ed7000400580070026156c2ab802b009612441dc83cd00ce0404044810700f603c432e82d90cb51d2e000800b000e004c2ad85570056012c192849107720eec1e683170b4e1d2c19183a907620a7c15782b30cba19c416c87490cb6033407380da8e970004004804b07760f343a281df08be116c33a807d012e02240608063017a1a0c24786a28eab00040058009002a001c00980110ab2155c2aa8495092e129c28e801703ca012c181830d058a124424982f905fa079c0f4832b03d607bc0f983390e8a078416d81d90ec2089c1ad822f046e08fc123824f0bb2175c2c9875506320c2418d8251070609241328241071a08e41b4827704620d8c188839506ba0c3c3b2839d04520d541e8831f069e0c2c2bf821b0a2a145c109820b040607ec1a0833b060a0ccc27584d106021b0c28c851103021b6c0d181988edb000400480070026156c2ae802d006a00f4025832505da0eec1e6874d04d210ac16e876d06320e1c129824b04861d2c18883ed0ed60a7c1d88293051a0a1c1cb82790ec61da417287530d1a11fc352806701c60224073807d019a1d24338476b8002002400380130ab6157401e804b05da0eec1e682b3056e19c4346847f080e1a943a480e301ce03323a5c0010016001c00985570a3a00f4186832505da1d84113835b045e0da41b5824106c60924187825106fe0fac1c2826704de09dc1ca82850e960a4c3af83b10b4e0a7c18b82b7080e1a323a5c7630e9609e23b6c0010016002400a8003001e001c0098005002215742ab8555092a125c253851d00960c0c18683250922124c1dc83cd05f20bf40f381e9065607ac0f7860b0bb2151c2a4875d06420c04184822906660d7419d823104720904124825104b60994136827507261db418883ed0ed615b43b3866305260abc14f83b08edb00f419282ed0e9a09a412f8255049a09141b6836b06ca090c187824b07d6094c1c0825d04ce09bc13b8395050a0e8c149875f0762169c14f8317056e101c346476b807a0c9402482ed0eca0fb43ac83a305260ec414f83b7056e0c9c23f868c8eb300040058007002600442ac85570aaa125424b84a70a3a005c0f2803d001a012c181830d058a0bb42488493079a0be417e81e70e8a077c0f082db03b20a141cd8395063e09dc2bf826f071a099c18d825d0abe094c1258243047608cc1b2835f061e08ac1ab83cf07a20d44185821d0a2a145c10a820d040a07f41a1833d060a0cd4268858b03e21b0c0f6816d030206a4196817b03460714194815902c606640da81bd05f61b8c287871d0dba18742cc870f0a7a1ad23adc0010016002400a8007002615742ab851d03ca00b401e830d064a0bb43a282db03b214fc2d1875f051a0a1c1cb82790eb610ac16e876904b61d543b1826506420c6413683a30c161d7413a828504520e4c1ca835d050609dc11883a104de08e4148826704820ebc12e824904a60dfc125831704861074203836b06220fb4346807f056e02241da805d00d20c9c3328487097a1aa23b4c0010016002400a80070026156c2ae85570a3a079401e830d05da1d1416d81d90ec2089c1ad822f046e08fc123825106fa092418b8241083a101c1b4831107da1a3403f808900ba019c03486650d4a12f430384870d511d6e000800b001200540038013000a00442ac855d0aae155424a8497094e147400b81e500960c0c18682c50922)) (q (ReplayFast.packedGroup 5 0x12c181830d0922124c17c82fd03ce07a419581eb0e9a09a412f8255049a09141ff83fd06220bfc1b6832f04660d7c115876106320e1c129824b04860dac118835d0452088c3a9821d067a08540fe820d04091d86000800b0006003c00380130aaa129c18185470a920c04184833506a20cf410e81fd042a083410247458002002c00480070026156c2ae85570a3a00ac01e804b061a0c9402482ed09220ee41dd83cd0e8a077c0f08761044e0d6c117875b0eaa0a4c3af83b10b4e168414f83b705460a9415682af05660adc15c82c10cea19c427284e70eb21a343b3836906221dac32e86a505b2196c24080db0e92039c06647678012001c009855b0aba1d341348241049209443b38319070e0dfc18b874b09020c443b586a48ecf00040058009002a003c00380130ab6155c025849107720f3430585c3064e120418b87490ece033418880e70cba036c32d47598002002c0048015000e004c2ab851d005e0c343a6826904be09541268245047a1d84113835b05be1d64188876507ce0f94187836306ce08e41af82410456092412887510eae0c64305875d064e08a4240835d062e0d941c0823b0496090a3abc0010016002400a800700260014008855b0aba155c28e80170042079401f804b061a0c9402482c505860ecc14a874503be078416d83c703b21d341348761070e0e14129837f04ce092c18b826f04860dc4240827704760c4c3528327072a0d94033860f0c020d74044832106aa01ac1d2830b0c5e0e7428b85130c4e17ec20a83c5059e0c7c370863f03720bbc0e281b30e491d46000800b002a003c00380130022155c2aa8495092e129c28e8017003e079401e804b06060c3416282ed0922124c17c82fd03ce1d140f082db03b21d3413487610d160b343a88319070e094c125824306e208ec18983650a4a0d74114835504460c2c10e85170a260854106820503fa0cf43a981f103da0cb419482fb0d6604dc0d38151038a04640dc86db0b82146435f47538002002c001800f000e004c2aa84a7060607d419a833b060207ec27f82030612082c1a7821b04251d46000800b00120054001800f000e004c00885570aaa125424b84a70a3a005c01281e500960c0c18682c50922124c17c82fd03ce1d140f082db03b21d34134825f04aa093430585470a921d741938301061208a41ab848306a20d74185821d06ca145c2898215047608341218373040a092c18981fd0702149419e8317066a121c0f886a903da0b4c19686db065206e417d81c5034e1aca3acc0010016002400a80070026155c2b1851d03ca0c343a282db03b21d34134825f04aa09341228761044e) (q (ReplayFast.packedGroup 1 0x119c3a38671059a025c06080a7017218f41f1868c8e9f001c009855b0e9e0c743a6875b0eda1d123a6c0010016001c00985570aaa125424b84a70a3a) (ReplayFast.packedGroup 0 0x10012000c007801f007a012c17683bb079a1d3c234846b0942))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x1000000002101000000000001200008110000082012000010400800041000240 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000002101000000000001200008110000082012000010400800041000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x17341938321063a0edc1c983b105060e841d4832308b61d323a8c0010016002400180070026156c2ae85570a3a14ec025830d0922124c1dc83cd0eaa089c1ad822f04720da41b18311061e0f9c20d87510eb6120420386a500ce04040898089020e045403d80f102161d2c31c83f90cb91d6e000800b0006001c009855d0aae15042a9803100961244249875b0cfe0b84336805f019a0224073807f01ae1a1c34683df0c711d6e000800b0006154c02584910926018405a8089018201fc04586870d1a0f7c31c47518002002400380130ab6157429d804b079a112424386570d4a01e404480668eb300040058003001e001c00985570aaa125424b84a70a3a14ec0258303061a124424982f905fa079c0f4832b03d607bc3aa822706b608bc11b823f048e1d5c134825f06fa0e04125824304761d6418787530e8e099c12e838506fe0c6412485470a920904180830904720ccc118833b06ba07ec1148203069e082c10d82128e8f09bc3a38277050a1d423a9c5a5064a012416183b305260eac1d88323053e0edc22d82ad057a1d4c3a647598002002c001800f000e004c2ab8555092a125c253851d00960c0c186849109260be417e81e703d20cac0f581ef0eaa089c1ad875704d20d8c1b2823906ba0904114824906fe0e1c18c85470a920c041848333069e0cec10d81fb0426082c1014757800e004c2ac855b0aba0c9402482c307660a5413882790eae0c841d2828705020e5c13d831d072215ac18d4757800e004c2ac855b064a012416183b3052a0a3c14485930b2a0c6c18e8391073209ea3aac0010016000c00780070026155424a8497094e012c181849109260be417e81e703d20cac0f581ef03e60ce40fc82010412084410c8221069a086c184821309fe082c1808203066607ec19d47538002002c0048015000e004c2ad855d0aae155424a8497094e14742a0853b00960c0c18683250092124424983cd05860be417e83b303ce0a540f4832b03d607bc0f9833903f20804104821104321124223846309120c5c193860f0c1a182c3048321063a0c6418483a5069a0a1c113839706b609e4117827104d20e1c1bf8249048208e41b4836306220c3c1f386568ea3001c00985590ab609fc1ca8279063a0e3c2b5831a8e9f00040058003001e001c0098555094e0c0c111834f043a0c2410a84ff041a0c04102833503fa0cf23a3c0070026157414683a3050e1d1c190474d8b4a1d140ef81e10d46139434e474b8002002c00380130ab6155c015804b09220b6432d47498002012c1dc83cd07ce19723a3c007002615642ad85930b2a0c6c18e838f072e09e23a2c1dd03b5) (ReplayFast.packedGroup 4 0x118c243832307561d1c13383850632182c2ec85cd064e0c8418e83b707260ec414183a907411d16000800b00120054001800f000e004c2ab8555092a125c253851d0a76012c181830d0922124c17c82fd03ce07a419581eb03de1d14303848309021d543a3826704ba0e143a5825306320c3c12585470a92106c121830106121d6c19983e706760c440fd836b040608c4105835d042608a41a7821a8eab00040058007002615742ab85410b4a0074018804b064a012424982c307660a4c1d583b106460a7c15a82bd05821d34354842708fa19ec33f82cb0c6a0b84052866d018202523a2c0010016002400a8003000e004c002855b0aba155c28e853b0b4a005c025830d064a0124162849109260ee41dd82c307661d140ef8755044e0d6c3ab82690d4a019c0898089022a01ac0378087021618e41e58753061e0d8c3a582670e8e0a4c1d583b106460edc3a6832708b2182c317831907c20e1c31d825307f2092c188824306d51d2e000800b0006003c00380130aae155424a8497094e14740258303061a124424982f905fa079c0f4832b03d607bc12e838504a60c6412585470a92090c180830904760ccc1b2833b06ba07ec1148203069e082c10d82128ea7002400a80070026156c2ae85a5064a01243a9874704ce0e1418c860b0bb2)) (q (ReplayFast.packedGroup 3 0x1d64234846b09421d5c14983ab07620c8c14f82b7057a1a34345874d059a0f6422d84590c7a18bc06c80e701851d5e00385410b4a0c9402482c307661d5c134825f0892111c3a882430496094c1c0825d062e099c231874707560c8a3a8c00100160024001800f000e004c2ab8555092a125c253851d0a76012c181830d0922124c1e682f905fa079c0f4832b03d61d6423484a108ca0bfc19781f5067607ec101820b0426086c3a7822906ba08c411d836b06ca0c4418783e70e92195c04980c101611d660048015000e004c2ad855d0a821694192804905860ecc3ac83170ea20904124825104b6099413682750e8a) (q (ReplayFast.packedGroup 2 0x124424982f905fa079c0f4832b03d61d64234846b0942119c23282ff065e07d419d81fb0406082c109821b0e9e08a41ae82310472090412487570e9a1d1c133825d04a60dfc1258317048608ec1b5836506220c3c20d87490cfe01ec04480608e9b0024001800f0aa6169400b801f064a012416282c30766) (ReplayFast.packedGroup 1 0x100160024001800f000e004c2ab8555092a125c253851d0a8214ec0258303061a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x1000000002201000000000001200008110000082011000010400800041000240 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000002201000000000001200008110000082011000010400800041000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3305c5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x200000000000000000000000000000002000000000000000000000 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3705cd)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x2000000000000000000000000000000020000000000000000000000 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
set_option maxRecDepth 65536 in
private def pr_19 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x7401281e500960c0c186849109260be417e81e703d20cac0f581ef0e8a078416d81d90e9a0c841808333067607ec101820b0426086c110822706b608bc11b823f048e093c1c1826504da09d41c9828307421d5c18486bf06a20d3c08c834906ae054418581410a2a145c28986db05a6146c18384170c9e192422182cb0c6d1d5e0048015001e001c00980110ab215742dc8017058a1d140f0874d064216fc30485bd064e0ed414c829307520e8c19182850b420e5413b826f071a099c18d83850abe09441ba83150a56169436886bb02ae05ec0b547558002002c0048015001e001c0098005002215742ab85550b72125424b84a70a3a005c00f81e500960c0c1868049058a124424983b907760be417e81e703d20cac0f581ef0e8a077c0f082db08da07643a683210e9e0db4119835f04561d5419383b705360a541d28287072e09e41388269070e094c125824306d608c41ae82290446087410a820d040a07f419e875706020ccc19a833b03e20cbc0fd81ed05fe080c196820b0652084c10d8221069e089c1aa830906b60c2c2df85c1045e1454289836904820924128838504ce09bc13b8395050a0e8c1498299076a0a8c31d82cd07c21b6c17d81b9099a07140d386b28eaf000400580150006003c0038013002215642ab8555092a125c253851d03ca012c181830d0922124c17c82fd03ce07a419581eb03de07cc19c81f90402082410882190e8a078416d81d90e9a13fc184834d044e0d541ad830b045e145428b85130a3214441b486db04820504124815104a204cc1c2873b04ce15ac1c7831a8eab00040058009002a001c00980110aba155c2aa8495092e129c28e801703ca00dc01d803d00960c0c18682c505da124424983bb079a0be417e81e703d20cac0f581ef03e60ce40fc82010412084410c874503be078416d81d90e9a0c843a7860906120d341a88227043a0d6c10a822f041a0da4102824103fa0cf43aa829f05360a541d28287072e09e41388269070e094c125837704860dac118835d04520d541a7830b0436145428b85130bf6084c105820303f60cec1998301099e128c28886db028206640a881a3023605fc36086bd0d6a0bac173852b0d1a0c5405c84790182025c33a47558002002c00780050022125424b8017003e079401b803b007a012c16282ed0922124c1dc83bb05f20bf40f381e9065607ac3a281df03c20b6c23681d90e9e0a8c15b875303e20cbc0f682ff065a18ec19482cd07c20bec26e84cd0d6604dc0c881510346046408d817f0d7e128c2fc86c105d61a3417386bd09ee1ada3a9c0010016001c00980110aaa129c00b81e5006e00ec01e8303058a0bb43a281e105b607643a781f5066a0cec18081fb099e128c2fc82030416084c10d834f06ae0c2c28a85170a26144436d8141033205440d1811b02fe1b0435e82eb05ce1a323a7c0010016002400a8007002600442ad855d0aae15542dc85b5092a125c253851d002e07940258303061a0124162849109260be417e81e703d20cac0f5874503c20b6c0ec874b05121d34190847308e211bc18882ff065e07d419d81fb0406082c109821b0e9e08a41ae823106d6090c12582530ea209a413882790e920c643a98287074a0a5414d83b7064e1834304831d0e820e6425185f904f609cc135838904aa09341bc8245062a0db4295823306be0d5c18585150a2e144c28886b50db605fc0d181988ea7001c00985590ab60a041cb827b063a0e442b5831a8ea300040058009002a000c00780070026155c2aa85b5094e1474181830d04be0e1c12a8319049a151c2a4824506020c241b6833504660cf41af81fd045608141a8820d043a08523a7c0010016000c007800700261554253830304460d3c10e8309042a13fc1068301040a0cd40fe833c8e9b00040058009002a001c00985590ab6155c2aa85b90b6a125424b84a70a3a012c181830d0922124c17c82fd03ce07a419581eb03de07cc19c81f90402082410882190e960a242ef860f0bb2175c2c985950bba0c9c18c830906360c741a68399044e09ec1ad8391045e09a411b8387047e094c123824b049e090c1c18265071a09dc1ca828505161d34238846f06220bfc1b5832f046207d41ae833b045207ec1a782030436084c105474d8002002c0038013000a00442ab8555092a125c253851d002e07940258303061a0b14248849307720eec17c82fd03ce07a419581eb03de1d140ef81e105b611b40ec874d06220da41b58241046209241ae825104520d541c2834f0616099c10d85150a2e144c1c7821304f2082c1cb8203050e07ec146833b052607d4199829903e20cbc18083b503da0bfc2888519099e0a8c196863b0db60ca41f081b905f607140d386b28e9b00040058009002a000c00285b5002e007c01e804b058a0bb4248849307720eec3a281df03c211b423a874700f603cc1578089020e0ed402880f902060a6431c86a705260ea431d847b08f20a3419182cd050e16841cb8279071e099c1c2825106ea0c542d2852b0d7605ac0bd815d02be1c4c382474b8012005400380130aba16e402482c3053a0a5c14783a7052a0c8414d860f076e0c9a3a4c009002a001c009855b0aba16e4024860b0bb217341938321063a0edc1cb829b050e0a541d247478002012c1dc83cd08e2198a3a2c1dd03b5) (ReplayFast.packedGroup 6 0xd74118836b062211d43ac80f3055e041c1da810305321a9c1d4847b06451d56000800b001200540038013000a00442ac855b0aba155c2aa85b90b6a125424b84a70a3a005c0f2804b06060c34162849109260be417e81e703d20cac0f581ef03e60ce40fc82010412084410c874503be078416d846d03b21d34190874f0e960c7430685cd0b9615ac193831906120c6c1a6822706b608bc11b823f048e093c1c18265071a09dc13e828307421d543a883b505320a4c1d483a3050a09fc13c838f04ce0e14128824906ea090411c836904620c441ae84750eb208a41aa80f3069e0c2c083821b0a2e144c08182130d4e082c23d847904060c8c18a81fb0b4a14ac19d86bb066605fc18081a30a32066436d47518002002c0048015000e004c00280110ab2156c2ae85570aaa16e42da8495092e129c28e801703ca012c181830d00920b14248849307720eec17c82fd03ce07a419581eb03de07cc19c81f90402082410882190e8a077c0f082db08da07643a683210e9e1d2c18e860d0b9a172c2b5832706320c2418d83b7069a0a6c14a83a5050e0a0413d839104d20e1c129824b04861d5415182af0eb20c441b5823106ba08a41aa834f0616086c28b85130426082c10181fb067607d419981f1065e0c040f682ff099e1464196863b0db60ca41f081b905f61acc0e281a68eab00040058009002a001c00980050ab2156c2ae85570aaa16e42da8495092e129c28e801f00960c0c18680490922124c1dc83bb05f20bf40f381e9065607ac0f781f3067207e41008209042208643a281df08da1d34190874f0e960c7430685cd0b9615ac193831906120c6c1db834d05360a541d28287050209ec1c88269059a1d54120824904a20e14133838f04f209fc14283a305260a641da82a30ea218ec118874106ba14441aa830a8eab00040058009002a001c00980050ab6155c2aa85b5092a125c253851d00960c0c186849109260ee41dd82f905fa079c0f4832b03d607bc0f9833903f20804104821104321d140ef846d0e9e1d2c18e85cd0b960c241a6822706b608bc11c836904620c441ae875906aa03cc18581070a2203e431d87408e9700040058009002a000c0078007002600142ae85570aaa16e42da8495092e129c28e801f00960c0c186849109260ee41dd82f905fa079c0f4832b03d607bc3a281df08da1d2c144874d06421d3c1cc827b04e609ac3aa85c70c16151c2a485c50e920c9c180830904f20ccc138833b04d207ec12f820304aa082c1268213048a086c11e834f046a08a41b0835d046208e4120824904a2096c132826d04ea0e4c14183a10eae1d1c1668751076a0a6414983a3050a0e5413b826f04ce0974129824b04860dac188875900f603cc044810700a203e431d86388ea300040058005092a125c025849109260ee41dd82f905fa079c0f4832b03d61d140ef846d0e9e0a8c157863b0eb20bfc188832f06d61d44121825304951d1e000800b000e004c00280110ab2155c24a84970a3a005c0f2803700960c34162849109260ee41dd83cd05f20bf40f381e9065607ac3a281df03c20b6c23681d90e9e1d1c14c83b505460abc159875906220db41b5823304860d7c125837906ae094c1c0830b04ba1d4428b851304ce07c4197838f03da0bfc18d832d0c76157c19483e105f61334359813702d206440d3815102f6068c0e2811f02ae05fc0dc86db0a361d4c3ad831508f219d417383f70d7a14b418b475b8e8a0784295859d0da11d4e000800b092e129c3a281df03c21d3427686ce8eb30004002804b07720f343a784750cc51d1e0038013000a157400b82c50e8a077c0f0846d0e9a0c843a7829307520e8c142839504ee09bc133825d04a6092c1bb824306d60c4423a874701e6041c08186a70b2e11ec23c8323062a14ac2d286bb0e0a05ac0bd815c8eaf00040058007002600142ab851d00960c343a281df03c20f1c28a85a109ea13f427c830b06ae0d641af8351046608741a4836d042a0c1c188820d082e11d410287470686024c157830501820ed41e280a9053218fc1d4845906451d56000800b00120054001800f000e004c002855d0aae15542da8495092e129c28e801f03ca012c181830d0922124c1dc83bb05f20bf40f381e9065607ac0f781f3067207e41008209042208643a281df03c20b6c23681d90e9a0c843a783190712095412682450eaa0c4423a874700f6024c07982af01120304083829f009e014402a80b901f2040c14d86390c761a9c14a82cd07c2165c23d84e309ca11e41d28287072e09e41388269070e094c1258243047608cc1af822b0eae133c25184ff06120d341a88227043a0d6c10a822f041a08dc102823f03fa091c19e824f070609943ac85150b420c2c191835507560d741d18231050a08e41ca824104ee0924137825104ce0e123acc0010016004424a8497002e079401b803b007a012c16282ed0922124c17c82fd03ce1d1416d81d90e9e1d642fc875303e207b4196832905f613743598137032205440d1811b02fe1b0435e82eb05ce1a323acc009002a001c00985590aba16e400b82c50e8a07843a68321064e0ed414c829307460a141ca827704de0e34133831b070a15ac128873b06ea04cc18a81510a5604e435a47578002002c0078007002600442ae85570aaa125424b84a70a3a)) (q (ReplayFast.packedGroup 2 0xbe417e81e703d20cac0f581ef03e60ce40fc82010412084410c874503be0784236874d06421d3c3a5831d0c1a17342e5856b064e0c64184831b076e0d3414d8227052a0d6c1d2822f050e08dc140823f04f6091c1c8824f04d20e0c1c3826504a60e341258277048609f414183a10eaa14542d0830b06aa) (ReplayFast.packedGroup 1 0x40058009002a001c00980050ab2156c2ae85570aaa16e42da8495092e129c28e804b06060c3402484910926)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_19 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_19).2 = 0x1000000000011000000000001200008120000082000100010400800041000240 := by rfl
theorem last_19 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000011000000000001200008120000082000100010400800041000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_19 ok_19
set_option maxRecDepth 65536 in
private def pr_20 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x1c00980110aba155c2dc85b50a3a079418680490e8a0b6c0ec875904520d7411882390eba1d8c2e985d50c1a17342ca85d1064e0c6419083b705360a541d58747074a0c8c134839d0eb60e1c188825307da0f9c219824b063e090c1b8857f04760c4c1b28525061e16b429387210de6052c0a881248ec7001c00985590ab615743b08267051a0a1c3b1831b071e09e413f8397050a0c741d1859506411d8e00380130ab615743b0826704de09dc2b58593063a0c841ca83a305091d86000800b0012005400380130aae16d428e830d0eb208a41ae823104720904124825104ba0e14129831904961d5c121822b047608cc1af475f8002002c0048015000e004c00280110ab2156c2ae85570b6a147401581e500960c341dc83cd0e8a0b6c0ec875904520d74118823904820924128860f0c1a182c190831d06320e941c2828704ce0e5c137827904ee09c41c7839504d20c6c142839d0eb60e1c1d1831104a60eac1fd83ed07ce10cc23a824b05360c7c1218371053e15fc301858f04760c4c15783650a4a198418782d90b1a149c3798721024a05440a5475d8002002c0048015000e004c00280110ab615742ab85550b72125424b84a70a3a079402582fb06060c34024849109260b0c17c82fd053a079c14b8329065a07b40f8874503be078416d846d03b21d2412a824d048a1d6423d875d06220db43ad823304d20d7c138822b06ae09e418587470a2a145c289829505360a7c1db82bf064e183c30686090bf60c8418e8309074e0e5c1a8839f043a0854106820503fa0cf40fb833506620c0417f851108de1b6c35381b90ada11dc0e2831f0366180c31287268ebb001400b802100960b143a281df08da0f1c1fd83e708ea1a9c04e80c1013e02a43178415078a113422c82cf0c7d1d6e000800b0012005400380130aae16d428e830d0e92095412682450eb208a41ae823106da0dac119824306be092c11582530eae0e1c18c47598002002c001800f000e004c2aa8495092e129c02582fb0606124424982f905fa079c194832d03da07c40fa833b03f6080c10582130436088c1a7821d0612085427f820d0602081419a81fd06791d5e000800b0006003c00380130aaa125424b84a700960bec181849109260be417e81e706520cb40f681f10a8e15241808309066a0d4419e821d03fa085410682048e9700040058009002a000c0038013000a155c2aa85b90b6a125424b84a70a3a005c00e804b05f60c0c1868049058a124424982c305f20bf414e81e706520cb40f681f103ea0cec0fd82030416084c10d874503be11b414a83ad05360a7c1db82af056a0aec15e82bf064e182c304831906120d3c114835d046208e4120824904a20e14133874b0eaa0c8c23d84550d461a7c22e845b08b2109c227862f00d6030c04480e7009e014406e863908de1a9c23a866b080a19ec16586348eab0054002801103ca00fc02180470e8a078416d81d90e920954126824505ee16843a885b30abe1d3431686130c221d541258253070e09a41388279072e0e7c3a982f3087a10d42198431085a11dc34b831105de0dac1b6837306ca0c4c18785250b46149c39986f7029a054409247538ea60c7a3aac001000a00ac0f2804b07720f343a282db03b2090c1b8823b06d60d9418883fb07da0f9c23a866106260c3c16c85250df2168c2d581250e6605440a647538002002c00380130022156428e81e5001a012c1e6874505b607642bf85af0b1e1c9c0ba81a102f6068c0ac8163031a1c7439985a50b461b8a3a8c0010016001c00980110ab2158c253851d03ca1d1416d81d906361c6c1c78391025a09e41348151072e0e1c0a5839f04a6092c121837104760dac1b2831107da0f9c2198313061e0c7c30086290afe16b4392474d8002002c00380130022155c2aa8495092e129c28e81e500960bec181830d0922124c17c82fd03ce0ca419681ed03e207d419d874503c20b6c0ec85b30e9a08cc1b2835f04560d5c1a8830b043a189c28b85130bf60854370820d033208140d18343031a1cd439b85a30b520c3c1e883048e9b1d2412a824d048a08ec1b682430622092c21982530e9a0e1c1cf8269072e09e4138474f8002001401581e500960ee41e6874505b60764121837104760dac1b2831107f60fb41f384750cc20c4c18782d90a4a168c29387350de605340a881248e9700040058007002600142ab851d00560794022804b061a0ee41e6874503be078416d846d03b20bd4224844b08c60c8c2d0874b04d20e1c129824b04860dc411d836b04660d94188835f07f60fb41f384750cc20d5c189830f0d4e0b6418586010a4a168c29385970c4e1cd4379814d02a204923a5c007002600142ac80430e8a0784138839104f20c6c1cb85b3073e1d2c3a682f308ee1a5a3a6c01103ca1d1416d81d9063e18a430185af0b1e1cac39b81a1034606323a5c005002207943a282db03b2135c216831f0c52180c2d787250e6e06840d1818c8e93002400a80070026156c2ae85b90b6a0124161829d052e097c134827104f21d1c14a829b076e0c9c307860d0c160c8418e8319074e0e24144826b073209ec1394747800e004c2ac855b0aba0a3c144874704f60e4418d856b0b260c741908397074a0a1a3a3c0070026156c2ae828107320a1c18e83a50b2a0c823a2c1dd03b5) (q (ReplayFast.packedGroup 4 0x2c00480150006001c0098005002215642ad855d0aae16d428e801f00560794025830d0092124424983b907760f343a281df03c20b6c23681d90e9209541268245047a08d41b0875d0ec2099c13782770ec60a4c14c875f064616841db83b505360a8c15782bf052a1d3c19083a5050e1d9413c8271071e09a418d875b0ad6157c2d98311063a0fec1f6843308ea0e543538661073a11e416c865b063e03c42bf85af0b1e041c07b86390c760b343b38253070e0c643ab822b06b20d7c18582330c3608ec3a983730b220c4a3b3c0010016001c00985570a3a005c0f2830d058a1d140f082db03b21d64114835d046208e4120875d0ebe0c8c2d0824b06ee0dc418a83130a5616942c886bb0e4205fc0d181a08ecb001c009855b04fe0e5c3b2831c8e9f001c00985590ab61d140f0875d0ec2099c3af83230b42164c2ca831b063a0e3c13c83970e9e0a1a3afc009002a16e402482c3053a1d8c1d683ab0ebe0a6c1db83268e9f00040058009002a001c009855d0aae16d428e81e5061a01243a282db03b21d64114835d046208e43ae876305260a641db83b505360abc14a828f0e8e0e941cf826906421d6c2ef85e10bb20c4418c83ed08660e1c18f82530496090c1b8823b062608cc2c8835f0e9e0d5c30d830a8ecb00040058009002a) (ReplayFast.packedGroup 3 0x10016002400a80070026156c2ae85570b7216d428e830d00920b0c14e82970eb208a41ae823104721d743b082670ebe0c8c3a483270c1e1834305860906420c7418c8309074e0a241cc827b0e8a09a413882790e8e0a5414d829f055e0aec3aa47458002002c0048015000e004c008855b0aba155c2dc85b50a3a0c3402482c3053a0a5c3a281e10eb208a41ae823104720904124875d0ec2099c13782770ebe0c8c2d08749064e183c306860b0c120c8418e831906120e9c1ca8289073209ec3a8855f0b661d34302862d0c261d6c1c3831106fe10cc18b87530e960e941ce47498002)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_20 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_20).2 = 0x1000000000011000000000001201008120000082000200010400800041010240 := by rfl
theorem last_20 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000011000000000001201008120000082000200010400800041010240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_20 ok_20
set_option maxRecDepth 65536 in
private def pr_21 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0xc1419984eb09be13e426883010d86133c25184ff0a8e04ec184831902a20d341c38117044e094c355835b049608bc121836906d60dc41b183130a4e0c3a3a4c0010016002400a8007002600141ea83d907ca15742ab85b90b6a1474025830d06220eec3a281df08da1d34237863b05461d3c1908221044e0d6c117836904820924128874904ce09bc13b8395050a0e8c1498299076a0c9c305860906320c241c3834f04a608a4125835d04860dac11847498002002c00480150006003c003801307ca155c2da851d061a0c4412e838504a60c64125854904860c241b5834f04620d74114474f8002002c0048015000e004c1f285590ab6155c2aa85b5092a125c253851d00960c0c18683110922124c17c82fd03ce07a419581eb03de07cc19c81f90402082410882190e960a1c2ec85d70b26165418c830906360c741a68397044e09e41ad838f045e099c1b4838504820944124474b8002002400a8007002600141ea83d90aba16e402583bb0e8a077c236874d08de18ec151829f05360a5414683a505260c8414c860f076a0c9a3a6c0010016001c009801107ca10bc2ac855b0aba155c2aa8495092e129c28e804b06060c3418880490922124c16182f905fa0a740f3829703d20cac0f582ff065e07d419d81fb0406082c109821b0e9a0c841d3874b05120c741cc827b04e609ac3a7822906ba08c41b582430496094c3a4826904e20e4413c831b072e1d1c1cf858f063d1d3e000800b0006003c00380130aaa129c1818223069e0874184821509fe08341808205066a07f419e47478002002c0048015000e004c00883e5085e155c2dc85b5092a125c28e81e300960c3418880490922124c3a281e105b607643a3839706320a1c1cf8389074a0c7c12a82950afe093414d8245076e0db419382330c12180c1af83090e820d3c2fc83570616145428b86250dc21c9c0dc81c503651d36000800b00120054003801307ca15642ad85570b72147418683110092183c2eb85930b2a0c9c184831b063a0edc1a7829b04520a541ae828f04620a241b58399048609ec125839104a609a43a4474b8002002c0048015000e004c1f285590aae16e428e830d0622012430685cb0ad60c9c184831b076e0d3c14d8229052a0d741d28231050e0dac140824304f6092c1c8825304d21d26000800b00120054001800f000e004c1f285570aaa16d4253851d06060c34188825f070e095418c824d0a8e1524122830106120db419a8233067a0d7c0fe822b040a0d44106821d04291d1e0048015000e004c2ad855d0b72012430585d90b9a0c9c190831d076e0e5c14d8287052a0e923a2c1dd03b5) (q (ReplayFast.packedGroup 3 0x155c2aa85b90b6a125424b84a70a3a012c181830d0622124424983bb05f20bf40f381e9065607ac0f781f3067207e41008209042208643a281df08da1d34237863b05461d3c190874b063a18342e685cb0ad60c9c18c830906360ed41a68299044e0a4c1ad83a3045e0a141b4827f048209e4124838f04a2099c1c2474b8002002c00480150006003c003801300220f6c1f483e50aae15542da8495092e129c28e801703c6012c181830d06220b14248849307820be417e81e703d20cac0f581ef03e60ce40fc82010412084410c874503c20b6c0ec874b050e0e5c13c827104d21d2410d82130416080c0fd83410676) (ReplayFast.packedGroup 0 0x2002c0048015000e004c00283d507b20f942ac855b0aba)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_21 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_21).2 = 0x11000000000001200008020000082000200010400000040020240 := by rfl
theorem last_21 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000000001200008020000082000200010400000040020240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_21 ok_21
set_option maxRecDepth 65536 in
private def pr_22 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x40058009002a001c0098005002215642ab8555092a125c253851d0936007c0f2804b06060c34248849307720eec17c82fd03ce07a419581eb03de07cc19c81f90402082410882190e8a077c16d846d03b2133426e874f08de09c4134838704a6092c121823b0eb617542e5856b0ba20c2418d834d071e089c133835b070a08bc1288237049209041b7823906d20d8c18883ed07ce1d4c189830f0c76149c16686f30d6604940a881368eb700040058009002a001c00980050022156c2ab85b90a3a126c00f802b03ca012c186804907720eec1e6874503be0b6c23681d9099a13743a7846f063a1d6c1ae823106ca08e41b5837106220fb41f384750ea61d1c189830f0c760e9429382cd052a1acc14d8137053e0edc0a882af064e0494330860105b21bca3adc0010016000c00780070026155424a8497094e012c181849109260be417e81e703d20cac0f581ef0eb61d7427f830106660cec0fd82030416084c10d875104411d76000800b002a001c00980110aaa125424b84a70936079402583030922124c17c82fd03ce07a419581eb03de07cc19c81f90402082410882190e8a0b6c0ec84cd09ba0c2439d834d02660d540a8830b026e143c359475b8002002c0048015000e004c0088555092a125c253849b03ca012c181849109260be417e81e703d20cac0f581ef03e60ce40fc82010412084410c874503c20b6c0ec84cd09ba1824184834d06aa0c2c28785170bf61acc36d81a7038a06e23a3c0010016002400a800f000e004c00280110aae155424a8497094e147424d801f03ca012c181830d0922124c1dc83bb05f20bf40f381e9065607ac0f781f3067207e41008209042208643a281df03c20b6c23681d9099a13743a7846f07da0f9c21987530c760b3435981370322069c3ac8151034607143048119023605fc0dc83090d7e0d3425185f90d6a1b0428185fd0e8e0c4c185837106aa08e4118835c8ea701bc07c8089020e016c07987528eb3000400580150006003c00380130022155c2aa8563092a125c253851d03ca012c181830d0922124c17c82fd03ce07a419581eb03de1d1416d81d909ba04dc0e3815103ae04b409981d10e361cec27f830106660cec0fd82030416084c10d82210ea20d74118836504720c3c120837104920c4c128838504ce09bc13b8395073a0c7c2c8858f0b1a1c823abc0010016002400a800f000e004c00885590ab6155c2aa85b9092a125c253851d093607940258303061a0124248849305f20bf40f381e9065607ac0f781f3067207e41008209042208643a281e105b6076426684dd0c1e175c2c98595064e0c2418d831d076e0d3414d8295051e0a241cc827b072209a41c382530496090c3aa83b505320a4c1468287072e09e41c78267070a09441248241047208c41ae83550616143c28b86b3026e069c0a881c5023206e43a386be8eab0004005800f000e004c00280110aae125424b851d0936007c0f2804b061a0ee41dd874503be078416d846d03b2133426e874f08de0a8c15f863b059a1acc09b8191034e05440d181c5023205fc0dc86bf09461ad429585030e8e0c2c1aa835d046208e41b5824106220ddc23a831508f21a9a3a3c01103ca1d1416d81d909ba146436d474f8002002c00480150006001c00985590ab615742ab85550b7216d424a8497094e14740258303061a0124248849305f20bf40f381e9065607ac17f8639065e014406b80f703ea02240738107067601ac03b807b010e031c07881fb0406082c109821b04421d441ae82310472090412482510ea60c443a7836b0632090c1c2824b04ce094c137838704ee09a43a5827104f21d1c3aa83210c1e164c2ca832706360c741db8391053609ec14a8399051e0a223aac0070026156c02482c3053a0a5c1d382890e921d5418e47478002002c0038013000a15742aa849b0096124c1dd874503be078423683c70b4213d427d832308f6191c32284610d3e1a8422b84590c5d1d2600480150b7201243068749064e09ec1db874705360a523aac0010016002400a8007002600442ab85b90b6a125424b851d09360794025830d00921244249874503c20b6c0ec84cd09ba0e5c1cc828704f60e94139829504d60a6c1c483b704aa0c9c1268609048a0c243a0836d069e12942fc82330d660d7c0d38357038a0c2c0dc85170db51d4e000800b001200540038013000a156c2ab85b50056012c24883b9079a0fec1f684750cc20b6432d4751802a003c008849b03ca1d140f082db03b2133426e822906aa0d3c18583090a1e145428b85c10d661b6c0d381c503711d3e000800b000e004c2ab851d061a1d343a78279045609c41af82690466097c1b68255049a09123a7c0010016000c00780070026155425383030a8e15241808309066a0d4419e821d03fa085410682048e9b002400a80070026156c2ae85b90092182c2ec85cd064e0c8418e83b7072e0a6c143829507491d2e0048015000e004c2ad855d0b7216d402482c3053a0eb414782890e8e09ec3a4831d072a0a143a58269070e0c6430585d9064e0c841db83a305360eaa3a5c007002615642ae8271072209e418d83970b260a1c1d283208e93002400a8007002615642da85cd0ad60c6418d8387072209a23a3c0070026156c2ae828107320a1c18e83a50b2a0c823a2c1dd03b5) (q (ReplayFast.packedGroup 5 0xa7c1da829b064e0a5430783a506411d1e0008007000a012c1dc83bb0e8a077c0f0846d0e9e11bc3ab85a109ea0a8c15e863b07de1a7c224869a8e9b00040058009002a000c0078007002600142ad855d0aae15542dc8495092e129c28e804b06060c34248849305f20bf40f381e9065607ac0f781f3067207e41008209042208643a281df03c211b43a7846f0eae14542d0830b0b92182c2ec85cd0a8e15242e1874d064e0c8418e8301061209e4199834d04e20cec1aa826903f60d7412f8203046209541058239049a084c3a382450436092c1a7825306ae09741af8267046609bc1b6827706220e543a58475050a0c8c1d1847b05261a9c14c82bf07691d5e000800b00120054001800f000e004c00280110ab2156c2ae85570aaa16e424a8497094e147424d801f03ca012c181830d0092124424983b907760be417e81e703d20cac0f581ef03e60ce40fc82010412084410c874503be0b6c23681d9099a13743a7846f0eae172430585d90b9a151c2a485c30e9a0c9c190831d06020c2413c83b706660d34138829b067609a414a81fb04be0e94101825504160934109824504361d441a7835d046208e43a3824b04a60974133826f071e09dc18d8395050a0e741d1829305320ed4151863b059a1acc09b81a7038e05440e281d7024a06e40e8875506e61d741b6831107da10cc189875b0b220c7a3aec0010016001c00980110aae14740f2830d0e8a078416d81d909ba08cc1b2835f06ae0c2c28b86db0af61d6c1f58435061e0c7c2c7858d0e411d6e0f2874505b6076426686f906251d56000800b000e004c00885570a3a0794186874503c20b6c0ec84dd04760dac119836506220d7c1f3843306ae0c3c18f830b0b1e163428b86db0af61c823a3c001000a004424d801f03ca012c1dc83bb0e8a077c16d846d03b2133426e874f08de090c1b8823b06d60d9418883ed07ce1d4c189830f0c76149c16686f10d6604940a881368eaf00040058009002a003c0038013000a00442ad855d0b7216d424a84970936007c0f2804b00920ee41dd83cd05860a7414b874503be078416d846d03b2133426e874f08de0c643ab8321074e0a243a3827904fe0a141d1829305321d5418e8399072e09ec1438273074a09ac14a83890536095414f83b705460acc193863b0c120fbc16686b3026e06440a881a3023205fc35f84a30d6a14ac3ad8379062a11e433a475b848608ec3ad47558002002c0048015000e004c2aa85b9092a125c253804b0606124424982f905fa079c0f4832b03d607bc0f9833903f208041048211043218342e58749064e0c2412983b5069a092c12187548e8f) (ReplayFast.packedGroup 4 0x82c1aa82130442086a3a6c0010016002400a800f000e004c2ab8555092a125c253851d093600ac0f2804b06060c34248849305f20bf40f381e9065607ac0f781f3067207e41008209042208643a281e105b6076426687570a2a0c2c3a6813702a2045c08c8123024a04cc3a885d706121afc1a684a306aa0d74118836504720dac1b8831107da0f9c189830f0a4e1aac2bb86f305b21bba3a8c0010016002400a8003001e001c009855d0aae15542da8495092e129c28e804b06060c34248849305f20bf40f381e9065607ac0f7874503c21d5c27c874d06320c8439d83a509fe0c04199833b03f60d0c101830504160f44109821b04421d441ae823106d60c441f684330eb11d1e000800b001200540038013000a00442ab8555092a125c253851d0936007c0f2804b06060c34248849307720eec17c82fd03ce07a419581eb03de07cc19c81f90402082410882190e8a077c0f082db08da076426684dd0e9e11bc3ab851506161824184834d069e0d5410d835d042608c4105823906d6080c1b8831103f60fb43a9833b062618ec19982cd06021acc25185f90bfa04dc360815102351d2e0048015000e004c2ae85b90b6a1d140ef81e10eae16843a6831904ba0e1c133826904de09c413b82790e960e5c191828708f60a3414982990e8e))) (q (ReplayFast.packedGroup 3 0xb6c23681d9099a13743a7846f0eae1454185874b0baa172c2ca85d106120c841a683a706aa0a241ae87490462094c11c824b06e2090c11d836b06ca0c441f683e70ea60c4c187863b0a4e0b3437986b3024a054409b474b8002002c0048015000e004c00280110ab6155c2aa85b9092a125c253851d0936007c0f2804b06060c34024849109260ee41dd82f905fa079c0f4832b03d607bc3a281df03c20b6c23681d9099a13743a7846f0eae1454185831d0e96094c1258243047608cc1af83570446087410a820d040a1d1c19383b705360a543a686b3059a129431d83010ea60ccc188833b06d607ec118820306ba) (q (ReplayFast.packedGroup 1 0x147424d801f03ca012c181830d0092124424983b907760b0c17c82fd053a079c14b81e9065607ac0f781f3067207e41008209042208643a281df03c2) (ReplayFast.packedGroup 0 0x10016002400a800700260014008855d0aae155424a8497094e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_22 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_22).2 = 0x1000000000011000000000001202008120000082000200010400800041010240 := by rfl
theorem last_22 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000011000000000001202008120000082000200010400800041010240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_22 ok_22
set_option maxRecDepth 65536 in
private def pr_23 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b0591)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_23 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_23).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_23 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_23 ok_23
set_option maxRecDepth 65536 in
private def pr_24 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xbf40f381e9065607ac0f781f3067207e41008209042208643a281df03c20b6c23683c703b21d4c237874b06320c241a6822706b608bc11b823f048e093c1c182650eae145427a84fd09f20c2c1aa835706ba0d3c118821b068e0dac10983070622082c20b84750eaa080c03d809301e604341a080890182041c08a830500aa02a4081810f078a1a9c320863f09c61304224864e8e9b001c00985590ab609c41c8827906360e5c2b5831c8eaf00040048015000e004c00285590ab616d400f804b07721d140ef846d0ea611bc3a583190eae0c441b48241049209441c2826704de09dc3a682cd0c760a8c1da829905260e8c142827f072a09e418e838f0ad60c6a3a6c0010016002400a8007002600442ac85570aaa16d424a8497094e147400b81e500960c0c18682c50922124c17c82fd03ce07a419581eb03de1d140f082db03b21d2c18c874d0e7615ac18d839104d20e1c129824b04860dac118835d04520d541a7830b0436145c28982130416080c0fd833b06660c0425185190d6a1b6c0bf81a303311d5e000800b0012005400780070026001400885590aae16d424a84970a3a005c00f81e500960c3416283b90e8a077c0f082db08da07643a9846f0e960c6423a875501e60abc08383b501f2040c14c863b0d4e0a4c166847b08f20e8c142827f04f21d3439d856b06360e341c7827704ce09f41c2828304a20e8412483750752090418a83230472169411886bb06ba04e40bf835502a2068c18581190332145c28986bf0a321b6a3a6c0010016003c24a8497002e0b143a5813303aa05440eb813903961ad425186be8e9700040058009002a000c0078007002600142ad855d0aae15542dc8495092e129c28e8017003e012c181830d00920b14248849307720be417e81e703d20cac0f581ef0e8a077c0f0846d0ea611bc2e385c90c1617642e685470a9217143a5832706420c74180830904f20edc199827105360cec134829503f6097c1d2820304aa082c1268213048a086c1a7822906ba08c411c82410492094412d826504da09d41c9828307421d3418884750eaa03cc1578107076a03e408182990c761a9c14983a9059a165c23d847907460c8c14285a1072a09dc137826704ba094c1bb83150b4a1aec382816b02f605723a6c0010016001c0098005002215642ab8555092a125c253851d003e07940258303061a124424983b905f20bf40f3874503be078416d846d03b21d4c237874d06d60db4121823304960de41af8253070208ac1ab825d06a20c2c133821d0692145428b851304de0e3c10a8277063608341ca8205050a0e740fe83a3067a0a4c1d58335053207c41da81ed05460acc15b82b905760cb431d8329059a0f8417d84cd0eae160c18f843d085a11dc34a4757800200dc01e804b05da0f343a281df0ea611bc189842b0eae0b9c3468407062e169c2a08323062a11ec33a4757800e004c2b1801703ca00d401e803f058a0bb43a281e105b607643a9846f0d7604e40bf81b5039205440d181c503ae045c0948131033206bc0e986dd0db6146c2848307082e1d5c203844305ca1074346868f0e5a115417783230b661cc23abc0070026158c00b803d008a0b1417683170a5a1c3435582f50a5e1cbc30d86fc8ea700040058009002a000c0078007002615742ab85550b6a125424b84a70a3a012c181830d0092124424982c305f20bf414e81e7052e07a419581eb05fe18e4197805103ea022419d807b03f6080c105821304361d4c114835d04621d54188875106d60c8412183a704960a24129874f04f609cc13587570a8e15243a48301061209e419a8271067a09a40fe825f040a0954106824d042a091410e836d06a208cc1af822a8eaf00040058009002a001c00980110ab2156c2ab85b90b6a125424b851d002e0794025830d00920b1424884930e8a078416d81d906320e1c1c4826904aa09c41c8824d04f20c6c122856b06da0c74119839706be0a1c1ab83a506160a5428a85170a260a6c1db83270c1217ec3a084a30a221ad436d817f034606623aac001000a012c1dc83cd08e211d433147538002002c001800f000e004c2aa84a70606088c1a7821d0612085427f820d0602081419a81fd06791d46000800b0012005400380130ab2156c2ab85b90b6a147418680490c1e17642eb85930b2a0c9c18c830906360c741db834f053608a414a835d051e08c4144836b0732090c13d824b0722094c13483868e9b002400a8007002615642ad855d0b7216d402483710496094c3a683210c1e17642c98595064e0c6418d831d076e0e1c14d8269052a0e44147827b05120e623a6c0010016002400a8007002615642ad85570b7216d428e830d00920b0c14e8297074e0a243a68319070e09a413882790e9e09ec139839104d60c6c1c4856b04aa0c74126839706e60a1c1b583a504620a541ae829b04520edc1a783270c120c223a7c009002a001c009855b0b7201241408399050e0c741d2860d052a0c9c1db829a8e9b00040058003001e001c00985570a3a0c342a48749061209e41a78271045209a41ae825f046209541b5824d06e51d2e0048015000e004c2ae85d906421d260048015000e004c2ad85b90092182c2e68327063a0edc1cb829b050e0a541d247478002002c00a800f0026125c25385bd0bb61b3a3a2c1dd03b5) (ReplayFast.packedGroup 6 0xd34144874f04f609cc135838904aa093412287470a2a168427a84fd09f20c2c1aa835d04620db41b5823304860d7c125835704a60d3c1c3821b068e09a410983070e9a082c20b828704060e941a08295075a0c1414d8323078a116414f82a50c7d1d1e000800b001200540078007002600142ae85570aaa16d424a8497094e147400b801f006e00f40258303061a012416282ed0922124c1dc82c305f20bf414e81e7052e07a419581eb03de07cc19c81f90402082410882190e8a077c236875308de1d2c18c87570c1e18241908309074e0d3414482270e9e0d6c13d822f04e609ac1c48255049a09143a3831106d20db4120823304920d7c3a482cd0c76023415180c1053e02e414d86890d0a0a5420682e7074a0a1c3a68269070e094c1bf824b062e090c296836b0d7208c409c835d02a20d5408c830b0a221afa3a4c0010016002400a8007002600442aa8495092e129c00b81e500960c0c162849109260be417e81e703d20cac0f581ef0e8a078416d81d90eae182418487490ea21ad4251830106660cec0fd82030416084c10d834f06ae0c2c28b85130bf61b6a3a8c0010016002400a800f000e004c2ae85570aaa158c2da8495092e129c28e81e5006e00ec01e804b06060c3402482ed0922124c16182f905fa0a740f3829703d20cac0f581ef03e60ce40fc82010412084410c874503c20b6c0ec875308de1d2c18c87570c1e1834304832106120e9c1a682890e9e09ec139826b071204e40e4815103ae046408d812d03a61afc38d84cf094617e4360862b0c220bac2ff875106160d541ae823106d6090c125825307020e1c18b82690e9a0a1c1d28295075a0a6c14f82b70d1a0b9c22a83230b661cd23a8c01103ca1d140f082db03b2145c28986e08e8f00040058009002a003c0038013000a156c2ae85570aaa16d424a8497094e147400b801f03ca00c401b803b007a012c181830d00920b14176849109260ee416182f905fa0a740f3829703d20cac0f581ef03e60ce40fc82010412084410c874503be078416d846d03b21d4c237874b06321d5c307860d0c120c8418e8309074e0d3414482270e9e0d6c13d822f046e08fc23a8755012603cc15780c1020e0a7c05c80f902060a6c31d86a7052a0b341f0859708f6138c23c83a5050e1d34134838704a6092c121823b04660d7c1158351043a0854106820503fa0cf43a386b5027205ac0e4815102f6075c08c811b024e05740af81d30d7e1c4c26785f90d8218ac30882eb0bfe1a34173873506460eac1d18285072a09dc1378267070a09441ba83150e0a0b8437f47478002002c0048015001e001c00980050022158c24a8497094e147400b81e500960b14248849305f20bf40f3874503c20b6c0ec874b0eae183c3068609094613c424c83010d7e0cd408c819303e205440d181ed026e04fc0c18189065a1d1c38d83290abe0bec36884dd0a021aba3a4c0010016002400a800f092a125c00b82c50e961d5c3048141033205440d1811902fe1afc25186b48eaf00040058009002a001c00980050ab2156c2ab85550b7216d424a8497094e147400b801f007a012c181830d00920b14176849109260ee417c82fd03ce07a419581eb03de07cc19c81f90402082410882190e8a077c236875308de1d2c18c8327076e0a6c14a828f05121d5c2ef85d70b2616542ee830906360c741a68399044e09ec1ad8391045e09a411b8387047e094c123824b049e090c1c18265071a09dc1ca828505161d243a8831108ea1d5407982af020e0ed407c8103053218ec353829307520b3423d8479051a0c8c143839704f20e3c133838504a20dd418a85a50d7605ac0bd815d02be1c4c38247518002002c00380130022155c2aa8495092e129c28e801703ca012c181830d058a124424982f905fa079c0f4832b03d607bc3a281e105b607643a8836b043608c4109835d04160d54101830b03f6145c289833b06660c0425185110a321ad436d817f034606623abc0010016002400a8003001e001c0098005002215642ad855d0aae15542da8495092e129c28e8017003e079401b804b06060c34162849109260ee41e682f905fa079c0f4832b03d607bc3a281df03c20b6c23681d90ea611bc3a5831906420e943a7828704f61d34134838704a6092c121823b04660d7c3ab85bf0b82172c27f85bd063a0c041cb833304f20cec0fd82030416084c10d8221044e0d6c1178237047e091c127838304ca09b413a839305060e843a4875906220da41b58241046209241bb835d04a20d541c2830b04ce144c137838f04ee0c6c1ca855f050a0e8c1498299076a0a8c159863b059a1b6c0b7819902f6068c0ab817f0da21aec2cb859d05ce19d418a47598002002400a80070026001400885590b6a005c00f804b058a0ee43a281df03c211b43a9846f0e960c6423a875501e60abc08383b501f2040c14c863b0d4e0a4c1d482cd0b2e11ec23c83a306460a141ca827704de0e34133831b070a157c12886d106ea055c18a817b0b4a05ac35d47498002002c0038013000a155c28e830d0e8a077c0f0846d0ea611bc28a85a106160d541ae823106d60c4423a875501e60abc08383b502060a6435383a908f60c8a3abc0010016002400a8007002600142ab85550b6a125424b84a70a3a07940258303061a124424983b905f2)) (q (ReplayFast.packedGroup 3 0x142ad855d0aae15542da8495092e129c28e804b06060c34248849305f20bf40f381e9065607ac0f781f3067207e41008209042208643a281df03c211b43a9846f0e960c643ab860f0c1a1824190831d06120d343a385150b420c2c1aa835d046208e4120824904a20e14133826f04ee0e5414283a30e9e0c4423a875501e60abc083829f02060a6c35383ab08f60c8a3a7c0010016002400a8007002600142ae85570aaa16d424a8497094e14740258303061a0124248849305860be417e829d03ce0a5c0f4832b03d607bc0f9833903f20804104821104321d140ef81e1078e1d2c18c87570c1e18241908309074e) (ReplayFast.packedGroup 0 0x10016002400a80070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_24 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_24).2 = 0x1000000000021000000000001210008120000082000100010400800041100240 := by rfl
theorem last_24 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000021000000000001210008120000082000100010400800041100240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_24 ok_24
set_option maxRecDepth 65536 in
private def pr_25 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83bb0095)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_25 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_25).2 = 0x8000000000000000000000000000200200 := by rfl
theorem last_25 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000200200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_25 ok_25
set_option maxRecDepth 65536 in
private def pr_26 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x9443a68327076a0a64149828d050e1d2c133825d070a094c18c83770b9a1524120831d061208e41cb823104f20d743ac474b800e004c2ac855b0aba09bc13b874b063a16542b5832106360e8c1c7828504fe09e23a5c007002615642ae8397072a09e4142838f07460c6c2c983208e9b00040058009002a001c009855b0aba155c2da851d061a1d4c307860d0c161824190831d06321d341d2830b050e0d541cb835d04f208c4138823904d209041c3825306ed1d3e000800b001200540018007002600142ad855d0aae16d428e801f0062012c186849109260ee41e6874503be0784236852b0ea2095412682450ea6089c1ad822f06220db41b4823304820d7c124822b04a21d3c18e874b0eae1d24305860900b6036c078808901ce041c037807d00fe033407b86390c760b343a6830b06aa0d74118836b04860de418a84790cea19cc1fb82e10cdd1d36000800b001e004424a8497002e079401b803b007a0b14176874503be078416d84f70a06076428985fb0db605040cc81510346046408d817f0d7e133c25186c10d7a0bac173868c8e9f00040058009002a001c0098005002215642ae85570b7216d428e81e5006e012c1868049079a1d140ef81e105b611b429584f70b3207643a9822706b6174c2ea860d0b9a16542b5832706320c8418d83b7070a1d3c14d826704f60a541c78391074a09e4134827f070e0a141ce82530746092c1bb82930756090c18a829906d611e41da823106c60acc15f835d0cea1a9c1aa82e707e6114c23b830b061e0c8c18f85130b12186c39487330342068c0c6474b8002002400a80070026001400885590ab615742da81e5006e012c02483cd05860a743a281df03c20b6c236852b09ee16640ec874b05121d4412a831d073209ec3ab860f0c161824190831906121d34125837904a60e0418a838708f209a4138839104f20c6c1cb8287073e0e9414a83ad05360a7c15982bf0cea1a9c17383f708a615b423b831706460c7c30286290afe16bc30187350e5206340d181a08e9b000400580070026001400885590aae15542b18495092e129c28e801703ca00dc01d803d00960c0c18682c505da124424983b905f20bf40f381e9065607ac0f7874503be078416d846d09d20f1c27b85030b3207643a9822706b6090c1b8836b04620d8c1ae822906aa0d3c185821b0a2617ec109820b040607ec19d83330602133c25185110db605040b7819902a205ec0d1811b025a058c0bf86c10e361af417585fd05ce0c4c346842b00fe02e404480c100ba023c3338669097612e420c8641061e15b42b285370e391d5e000800b001200540038013000a15642ae85570b7216d428e803700960c3402483cd0e8a077c0f0846d0a5613dc2cc874b0ea6089c1ad8327076e0a6c14a8757064217842ec85930bba1d3418c831b04d20e1c1c2825306fe099c1258377071e090c18a827906d611e41cb8363050e0e7c146829307560a641da82b3057e19d435382e707e60fdc2298477061e0c5c191831f0b1214bc29687310e1205340a881288eaf00040058009002a000c00780070026155c2aa85b5092a125c253851d00960c0c186849109260be417e81e703d20cac0f581ef074a0a1c1cb827904e209a43ab83090eb20d74118836b0486092c12983870632151c18083330eaa0cec10d81fb0426082c10147598002002c00480150006003c0038013002215642aa85b5092a125c25381e500960c0c248849305f20bf40f381e9065607ac0f7874503be078416d84f70a0607643a9822906aa0d3c185821b0a26084c105820303f60cec19983010a8e144428c83190db60e140a0826702a20e3c099831b0b261cea3abc0010016002400a8003001e001c00980050022155c2da851d03ca00dc025830d079a1d140ef81e105b611b429584f70a0616640ec8753044e0d6c2e0854906320e1c1c2825304ce092c1bb826f04860c5413b836b08f20e541188363050a0e741ae83a306aa0a4c1d5830b0532144c1da82b3057e19d435382e707e6114c23b830f06460c7c2c4861b0dc21ccc0cc81a303191d56000800b000e004c00285570aaa125424b84a70a3a012c181830d0922124c1dc83cd05f20bf40f381e9065607ac3a281df03c211b4295875104aa0d3c1a88229043a0d7410a823106ca08341b58205048607f41258379067a094c18a833504ba11e40f8832f04ce07b417f826f065a09dc1948395050a0e741d1829305320ed415182b3057e18ec33a86a707c20fcc23b82fb061e160418f47538002002c001800f000e004c2aa8495092e129c02583030922124c17c82fd03ce07a419581eb03de07cc19c81f904020824108821904420d3410d8309042613fc105830104060ccc0fd833a8ea3002400a8007002615642ad855d0b7216d4024825f04d209c413c874d06421d3c13d8273072209ac18d83890ad60c6418e860b072e0c9c14383b7074a0a6c14a474f8012005400380130ab616e4024874b05120a041cc8287063a0e943068295064e0edc14d474d800e004c2ac855b0e960a242c9859506360c741c8839904f51d2e0048015000e004c2ae85b900920b0c14e8297051e0e9c14a83210536183c1db83268e9300040058009002a001c009855b0aae16d4015804b09220b6432c47478002012c1dc83cd08e2198a3a2c1dd03b5) (ReplayFast.packedGroup 3 0x2002c001800f000e004c2ab8555092a125c253851d00960c0c186849109260be417e81e703d20cac0f5874503c214ac3a882550ea611cc238846f062a0c4417f8379065e090c0fa836b067608c40fd835d040608a410582230426087410d8215069e0834184820509fe07f4180833d06691d4e000800b00120054001800f000e004c002855b0aae16e42da851d003e012c186849109260ee43a281df03c211b42958753044e0d6c1178237047e1d3c23a874700f6024c07982af01120304083829f00a202e407c8103053618e435382950c7611e4166831506ea))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_26 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_26).2 = 0x1000000000021000000000001220008120000082000100010400800041100200 := by rfl
theorem last_26 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000021000000000001220008120000082000100010400800041100200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_26 ok_26
set_option maxRecDepth 65536 in
private def pr_27 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83bb0095)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_27 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_27).2 = 0x8000000000000000000000000000200200 := by rfl
theorem last_27 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000200200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_27 ok_27
set_option maxRecDepth 65536 in
private def pr_28 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x2f05bd)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_28 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_28).2 = 0x20000000000000000000000000000000200000000000000000000 := by rfl
theorem last_28 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000000000000000000000000200000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_28 ok_28
set_option maxRecDepth 65536 in
private def pr_29 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x1c00980050ab615742fb85f50be6012c18e831f064201241dd82c3053a0a5c1d3839f072e09e413882690e8a077c25083e107960c641c382530496090c1b5831107ca0fe4319863b0146030404647558002002c0048015000e004c0088563094e14742fb85f50e8a07842f18119032605440d1813d03121c6c2f2855f0d951d4e000800b00120054001800f000e004c00280110ab615742ab851d0c2a17dc2fa85f30be2007c01281e500960c24186831d063e0c8402483bb079a0b0c14e8297074e0e7c1cb827904e209a43a281df03c20b6c0ec874909420f2c18c838704a6092c121823b04660d7c11583510e9a0f443a782030416084c10d8349069e08a41ab835d061608c428a851304720dac120831104920fe41f38251070a099c1378277072a0e741d2829505360a7c1db82a305520abc15b83270c76198c24182cd095212ac3a882d30a36190c20b83068ea300040058009002a003c0088495092e17cc2f8801703ca00dc01d803d058a0bb43a281e105b6178c0ec86db028206640a881a30232046c0bf86bf099e128c35e86c105ce0bac346474f8002002c00380130022155424a8497094e005c0f2804b06060b14248849305f20bf40f381e9065607ac0f781f306721d140f082db03b207ec1a0833b060a07d419984eb09be13e426881f106021b0c0f684cf03020cb40d1832903220bec25286ae8e9b00040058009002a001c00980110aae15542b18495092e129c28e85f70bea17c400b81e50076012c1818309061a0b14248849305f20bf40f381e9065607ac0f781f3067207e41008209042208641a6874503c20b6c2f181d90e960d3c10d82130416080c0fd833b03ea0ccc0f8830103da133c251832d06520bec25284dd0d5e04dc0b481a702a205ec0e28117023604ac096815503721c6c2f2855f0d96142c26a86c10d560bac3a6830f06ca0d741aa830b0a2a1b6a3a6c009002a18542f9803d05da149c29787188e9700040058009002a003c0038013002215642ad855d0aae125424b851d0bee17d42f985f1003e0794025830d063a0c7c190804907760b0c14e8297074e0e7c1cb82790e8a078416d85e303b208a41ab835d061608c41b285150a2608e41b5830f04820c4412483f904a20e14133826f071e09dc18d83950bca157c1ce83a5052a0a6c14f82a30c760b343a585190a161afc365811902a204f23a5c0010016002400a800f0022125424b86150be617c400b81e5007600f416282ed0e8a078416d85e303b21b6c0a0816f033205440bd81a3022e046408d812b02aa05fc35f86cb099e128c26a86c10d7a1aac175853f0a4e1c623a4c0010016002400a8003000e004c008855b0aba155c2aa8495092e129c28e86150bee17d42f88017003e0794017804b06060c24186831d063e0c8402482c50922124c1e682f905fa079c0f4832b03d61d140f082db0bc6076417f832f03ea0cec0fd82030416084c10d834f04520d74118823904820924128825b04ca09b413a839307360e8c14982990e920b3431e8071014e02240608051012618e423485b708ca0c9c1db829b052a0e941ce839504ee09bc133825d04a6092c121823b06d608cc188835f0cba08ac1ab82df06a20c2c10e85150a260854106820503fa0cf40fb833506620c040f68519065a1b6c19481b905f607140d386b08e9300040058009002a000c00380130022156c2ae85570aaa129c28e86150bee17d42f8801703ca00dc01e804b06060c24186831d063e0c8402482c505da1d140f082db0bc607643a483d10e8e11a423585b7064e0ed41db82b705361a2c14a82e7074a0e741ca827704de099c12e82530496090c11d823306be08ac1ab83510616087428a8513042a083410281fd067a0cd418084a30a22146436d86bd0332068c0bf47478002002c0048015000e004c00885590ab615742ab8495092e147430a85f70bea17cc2f8801703ca00ec01e804b061a0c7418f832100920b14176849109260b0c14e8297074e0e7c1cb827904e209a43a281e105b6178c0ec83190e820e141c384cf0946099c129838f04960c6c12185e50abe08ec119836506be0c3c1ab830b0a2a144c28885190db605040b7819902a205ec0d18117023604ac0aa817f0d821b2c35e82eb09aa14fc35585270e311d26000800b001200540038013002215642ad855d0aae125424b851d0bee17d42f985f1002e07940258309061a0c7418f832100920b14248849305860a7414b83a7073e0e5c13c827104d21d140f082db0bc607643a4874706321d041c2838704ce094c1c7824b0636090c2af823b04660d7c115835706a20c2c10e85150a26144428c82150db608340cc820503460d0c0c0830509a21b0a3a4c0010016002400a8003000e004c00885590ab615742ab851d0c2a17dc2fa85f1002e07940178037007a012c184830d063a0c7c1908049058a0bb424884930e8a078416d81d90c5e01ac061808901ce014406f863908d211ac2db86890d160c9c16f82e7076e0a6c14a83a5073a0e5413b826f071a099c18d825d0abe094c125824306e208ec1b5823306ca0c441af830f07da08ac1ab831306a20c2c293821d0a2a144c10a820d040a0d0c182856709a21b0c37681cf03ae07323a3c009002a000c30a803d05da11a423585b7064e0ed415b868907e21a2a3a2c1dd03b5) (q (ReplayFast.packedGroup 5 0x17c40f2804b06060c24186831d063e0c84024849109260b0c17c82fd053a079c14b81e9074e0cac1cf81eb072e07bc13c81f304e20ce4134874503be0b6c0ec84a107960c641c382530496090c11d823306be1d4c28984df06160d5c1a7821b0426082c1018341060a0f441e0874c8ea700040058009002a003c00380130ab615742ab8495092e14742fb85f50be617c400f81e500960c24186831d063e0c841dd874503c20b6c0ec87530e9a0f443a782030416084c10d834f04520d5c1ae830b0462145411c836b04820c4412483f907ce09441c2826704de09dc1ca839d074a0a5414d829f05460adc31d82cd0ea2142c28c87550d7d1d4e000800b0012005400380130022155c2aa8563092a125c253851d0bee17d42f8801700320794025830306120c34162849109260be417e81e703d20cac0f581ef03e60ce40fc82010412084410c834d0e8a078416d85e303b21d4c16383d307820f3c3a5834f0436084c105820303f60d0419d8305066613ac27c84d10d860c0409d816d0302128c0a8817b0346045c096815503321aac38d85e50d96142c3ab830b06aa0d74118836504720c3c1b8852706251d5e008874503c2178c28886da8ea700040058009002a001c00980050022155c2aa8495092e129c28e85f1002e006c0f2804b06060c2418682c50922124c17c82fd03ce07a419581eb03de07cc19c81f9040208241088219069a1d140f082db0bc607643a983c305920f041e787470eae08c41ae822906aa0d3c185821b0a2a144c10987590416080c0fd834106760c1419984eb09a21b0c18081810a22068c0cc86da8e8f00040058009002a000c00380130ab615742ab8555092a125c253851d0c2a17dc2fa85f100960c0c184830d063a0c7c19080490922124c1e682f905fa079c0f4832b03d60bfc19781f5067607ec101820b0426086c1a7822906ba08c411c82410492094412d874704ca11a42db846504da0c9c13a83b707260a6c1cd829507460e94149839d05320e541da8277055e09bc133825d04a6092c121836b06220f9432e47598002002c0048015001e001c00980110ab615742ab85550ac6125424b84a70a3a17dc2fa85f30be2005c0f2804b06060c24186831d063e0c8402482c50922124c16182f905fa0a740f3829703d20e9c195839f03d60e5c0f7827903e609c419c826903f2097c1008255041209341088245043208f41a6823506c21d140f082db0bc6076428585090eaa1afc28c830b06aa0d641ae83510462087410a820d040a1d5c17f832f03ea0cec1a1830509d61b0c09d816d02a205ec09681550e36179436547578002002400a8003001e) (ReplayFast.packedGroup 1 0x2587450e920f3c3a347458002002c00480150006003c0038013000a00442ad855d0aae155424a8497094e14742fb85f50be6)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_29 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_29).2 = 0x2001000000001000000000001200108100010082000000010400800041001240 := by rfl
theorem last_29 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2001000000001000000000001200108100010082000000010400800041001240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_29 ok_29
set_option maxRecDepth 65536 in
private def pr_30 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83b90095)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_30 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_30).2 = 0x8000000000000000000000000000002200 := by rfl
theorem last_30 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000002200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_30 ok_30
set_option maxRecDepth 65536 in
private def pr_31 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x125c253851d09b214042f8801700960c0c184830d058a124424982f905fa079c0f4832b03d607bc0f9833903f20804104821104320d34113835b045e1d140f083fd07f20c441b4836b048208c41bb835d062a08a41aa852b069e0c2c10d85150426082c10181fb06760ccc18084a30a221ad436d817f034606623a5c0010016002400a8003000e004c2ad855d0aae155424a8497094e147430a85f70bea17c400f81e500960c0c184830d063a0c7c19080490922124c17c82fd03ce07a419581eb03de07cc19c81f9040208241088219069a1d140f082db03b20b341ef874b069e086c1a382130416080c0fd833b03ea0ccc0f8830103da133c251832d06520bec3a68755064e0ed41db82b705360a541d2839d072a09dc1378267070a09441248241047208c41ae8355061614543a447558002002c0048015000e004c00280110aae15542b18495092e129c28e84d90a0215bc30a85f70bea17cc2f8801703ca00ec01e804b06060c2418682c505da124424982f905fa079c0f4832b03d607bc0f9833903f20804104821104320d343a281df03c20b6c0ec84830eaa0d741aa830b0a2a1b6c3a4814102de066403f82b702a205ec0d18089053e046c090812d02be05940bf806905361b0438d86b507560bac2f5852b09de1c4439e862106461224354847d060e13cc36947558002002c0048015000e004c00280110ab6157424a851d09b217dc2fa85f3002e00ac0f2802f063a0c7c19082c50e8a0b6c0ec823106ca08e41b5824106e20c44124825106fe0e14133826f04ee0e541ce83a5052a0a6c14f82a9055e0adc3a7875505be0f9c1f686b3061e0c4c09b852702a2045c09181250d5615dc37982d90ddd1d560008009002a001c00980050022158c25a84d90c2a17d400b81e5006e00f402582c505da0f343a282db03b2198c34684a909560b9c3a8813902fe05440d181170236047409781910d821acc3aa830709e61aac366854f0e3d1d5620b847d0c851d4e00480150c2a1d140f085a109fa0c8c183848908fa1aa23a8c017058a1d140ef81e10d7a13dc35b474f8002001400884d9002e00ac0f2802f0076012c16283cd0e8a0b6c0ec848108fe0bac18b83130d8214c408d8195036e05440d181c5026e05f40d686b30d560b7c2bb865d05b21bd23a6c0010016002400a800f000e004c2ad855d0aae155424a8497094e147430a85f70bea17cc2f88017004a00ac0f2804b06060c24186831d063e0c8402482c50922124c17c82fd03ce07a419581eb03de07cc19c81f9040208241088219069a1d1416d81d905a615ec28c85090a1a1534185830706aa0d74118823904820dc4124825106fe0e14133826f04ee0e541ce83a5052a0a6c14f83b705820c9c24184850d52120423f8317062614c4355816702fa05ec0d1815b033a1bd416c86ee8e9700040058009002a003c0038013000a00442ad855d0aae155424a8497094e147426c86150bee17d42f985f1002e00940f2802f001a012c181830d063a0c7c1908049058a124424983cd05f20bf40f381e9065607ac0f7874503c20b6c0ec822906ae0d7418582310a2a08e41b5824106220924128838504ce09bc13b8395073a0e9414a829b053e0edc15482af056e0c9c241874905a6146c28c850706021afc1998119067605440fd8135026e080c356820b0d66084c16f83490cc60c1c25484ab082e190a3a4c0010016002400a800f000a004424a849709b214042f985f1002e07940178037007600f400682c505da1d1416d81d90db605040b78199037205440bd81a3038a046408d815302fe069c35f86ad099e128c35986c10d7a0b7c17582e70d191d1e000800b00120054001800700260014008855b0aba155c2aa8495092e129c28e84d90a0218542fb85f50be2005c00f81e5005e012c1818309061a0c7418f832100920b142488493079a0be417e81e703d20cac0f5874503c20b6c0ec82ff065e07d419d81fb0406082c109821b069e08a41ae823104720904124825104b60994136827507260e6c1d1829305321d1c166863d00e2029c04480c100a2024c31c84690b6e119419383b705360a541d2839d072a09dc137826704ba094c125824306e208ec1b5823306220d7c32e83ed04560d5c16f831306a20c2c292821d0a2a0854106820503fa0cf40fb833506620c040f68519065a1b6c19481b905f607140d386b28e8f00040058009002a000c0038013000a00442ad855d0aae1554253851d09b2140430a85f70bea17c400b81e5006e00f41818309061a0c7418f832100920b14176874503c20b6c0ec874708d211ac2db8327076a0edc15b829b0d160a5417383a5073a0e5413b826f04ce0974129824b048608ec119835f04560d5c1a8830b043a145410a820d040a07f419e83350602128c28885190db61af40cc81a302fd1d1e000800b00120054001800700260014008855b0aba155c24a84970a3a136428085f70bea17cc2f8801703ca00bc01b803b007a0034025830d063a0c7c1908049058a0bb4248849305860a7414b83a7073e0e5c13c827104d21d140f082db03b20c6431c8741070e014426784a304a60224125807f048608ec119835f06ae0c2c28a85110a321b6c0a0816f033206e40a8817b0346071408d815302fe069c36086ad0d7a0bac35982e705be1a1a3a2c1dd03b5) (ReplayFast.packedGroup 6 0x17cc00b8019005a00bc01d803d001a012c16282ed09221d140f0874b058e128c3a7830b0a2a1d843a4814102de06640dc807f02a205ec0d181c50112046c095815302fe069c0d7804d0d821ab43a886b30c620bac16f82dd0e3214fc37e474f8002002c0048015000e004c2ad855d0aae155424a8497094e147430a85f70bea17c400c81e5008a012c1818309061a0c7418f83210092124424982c305f20bf414e81e703d20cac0f581ef03e60ce40fc82010412084410c834d0e8a0b6c0ec874b097a1314163835506ae0d741a7823104360d1c11c836b042609041b8831104160924101825106fe07ec1c2833b04ce07d413781f104ee07b41ca832d073a0ca41d282fb052a0eb414d829f076e0abc16083270e9e1d4c354848905ea121c2428323062e0c1c2d384f30daa1d44090815102711d7e000800b0012005400780070026156c2ae85570aaa125424b84a70a3a18542fb85f50be617c400b801900360794006804b06060c24186831d063e0c8402482c50922124c16182f905fa0a740f3829703d20e9c195839f03d60e5c0f7827903e609c419c826903f20804104821104320d343a282db03b21d2c16383d305920f041e786ad026a054c0a8817b022e04640b786bf0ec2128c185835506ba08c411c82410492094412d826504da09d41c9839b07460a4c14c875d064e16dc18c838704a6092c121837104760c4c119836506be0c3c1ab8527069e1aac10d84d104260c14105820306811d56000800b0012005400180070026156c2ae85570aaa125424b84a70a3a17dc2fa85f30be2006c006804b06060c24186831d063e0c84024849109260b0c17c82fd053a079c14b81e9074e0cac1cf81eb072e09e4138826908d20c641c382530496090c11d875504660bfc3a3874106be0cbc16481f50d5a0cec0a981fb02f6080c0b7820b0ec2084c185821b06ae0d3a3a5c0010016002400a8003001e001c00980050022156c2ae85570aaa158c24a8497094e1474280856f0c2a17dc2fa85f30be2005c00d81e5007200f4006804b06060c24186831d063e0c8402482c505da124424982c305f20bf414e81e7052e07a41d3832b073e07ac1cb81ef04f207cc138833904d207e41008209042208641a6874503c20b6c0ec874b07860b241e786ad026a054c0d2815102f6071408c812d02d605bc0bc81c10d7e1c6c26784a30bd61d6c3b0830b06aa1d7c1ae82e908d208c439e831904721cfc1c382410b42094c1258377048608ec1b5836506220c3c1ff85a3062a14ac35c4761800a004426c85010e8a078428a85110db51d7e000800b0012005400380130ab615742ab8555092a125c253851d0c2a17dc2fa85f30be2012c1818309061a0c7418f83210092124424982c305f20bf414e81e7052e07a41d3832b073e07ac1cb81ef04f207cc138833904d207e41008209042208641a6835506ba08c411c82410492094412d826504da09d41c9839b07460a4c14c875d064e16dc18c8387070a094c133824b04de090c13b823b06d60e541198311073a0d7c1f283a506ae0a541a7829b04360a7c10982a1041618cc10183e103f60bfc19d81f5065d1d760008009002a000c00380130ab615742fb85f50be6012c18e831f064201241e683b5076e0abc14d8295074a0e741ca827704de099c12e838504a60c64125846504860dac18883e50cb91d6e000800b00120054001800f000e004c2ad855d0aae147430a85f70bea17cc0f28037007a0c3418e831f06420bb43a282db03b21d6428c850506ba0c2c3a8823105ce08e4120824904a2096c132826d04ea0e4c1cd83a305260a643a6831908d211ac2db8327076a0adc34683d90d151d36000800b0012005400380130ab615742ab8555092a125c253851d0bee17d42f8804b06060c24186831d063e0c84024849109260b0c17c82fd053a079c14b81e9074e0cac1cf81eb072e07bc13c81f304e20ce413481f904020824108838704a6092c121874d04760d1c119834f06be0d5a3a5c0010016002400a8003001e001c00980050ab615742ab8555092a125c253851d0bee17d42f985f100960c0c184830d063a0c7c19080490922124c1dd82c305f20bf414e81e7052e07a41d3832b073e07ac1cb81ef04f207cc138833904d207e41008209042208641a6822706b608bc11b823f048e093c3a281df0e8e12841e5831907060e1c132825304da092c13a8243072608ec1cd823307460d7c149822b05320d443a587570eb20d74118823906d60904188824907f2094431d83850546099c14f826f053609dc14a8395074a0e723acc0010016002400a80070026155424a8497094e17c40f2804b06060c24248849305f20bf40f381e9065607ac0f781f3067207e41008209042208641a6874505b607641148355069e0c2c10d851904260c041058333040607ec19d47578002002c0048015000e004c2ad855d0aae155424a8497094e14742fb85f50be2012c1818309061a0c7418f83210922124c1dd82f905fa079c0f4832b03d607bc0f9833903f20804104821104320d343a281e10eaa18ec04682a301820a7c05c829b052a0e941ce839504ee09bc133838504a20924120823904620d741148355069e0c2c10d85150e92084c288820b0602080c19981fb06751d56000800b001200540038013000a00442ab8555092a)) (q (ReplayFast.packedGroup 4 0x2c00480150006003c0038013000a156c2ae85570a3a18542fb85f50be617c400c801f03ca012c184830d063a0c7c190804907760b0c14e8297074e0e7c1cb827904e209a43a281df05b607643a582c70eaa1d641ae823104720904124825109420f2c18c8387070a094c133824b04de090c13b823b072a08cc1ce835f074a08ac14a83ad06a20a6c14f83b705460aac15e82c1064e18ec166875f094614643a6830a8ebf00040058009002a003c0038013000a00442aa8495092e129c26c85010c2a17cc2f881e500960c0c184849109260be417e81e703d20cac0f581ef0e8a077c0f082db03b21d2c25b84bd098a1d5418086bf0666046419d815103f60504101820b0426086c1a4834f06ae0c2c28a851b0dba0c1c310848506461aa422784090d3e138c32747558002002c00480150006003c0038013000a00442ad855d0aae155424a8497094e147426c85010bee17d42f985f1003e012c1818309061a0c7418f83210092124424982c305f20bf414e81e7052e07a41d3832b073e07ac1cb81ef04f209c4134874503be07843aa875f0e8e12841e58319070e094c125824304761d5c11982cd06be1d3c18086bf0666046419d815103f60504101820b0426086c1a783570616145436d474f8002002c0048015000a004424a84d90c2a) (ReplayFast.packedGroup 3 0x10016002400a8003000e004c2ad855d0aae125424b851d0bee17d42f985f100320794025830d063a0c7c19080490922124c161829d052e0e9c1cf839704f209c4134874505b607643a582c70eaa1d641ae82310ebe11a418c838704a6092c121836b06220fe43a084a30a321d34185475f8002002c0048015000e004c2ad855d0aae125424b851d0c2a17dc2fa85f30be2006400d800d00960c3418e831f06421244249874b058e1d543ac835d046208e4120824904a2096c132826d04ea0e4c1cd83a305260a643af874705921d74356832702a616dc0bd874102d6128c3ad475f8002)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_31 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_31).2 = 0x2001000000001000000000001200208110010082000000010400800041001240 := by rfl
theorem last_31 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2001000000001000000000001200208110010082000000010400800041001240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_31 ok_31
set_option maxRecDepth 65536 in
private def pr_32 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x284af0021)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_32 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_32).2 = 0x200000000000000000000000000000002000 := by rfl
theorem last_32 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_32 ok_32
set_option maxRecDepth 65536 in
private def pr_33 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x804104821104320d343a281e105b6178c0ec81f5066607c418081ed065a0ca417d84a509ba1acc0c881a7034607140bf81b90d6a14ac18a837904860dac118835d06aa0c2c28c86da8e9300040058009002a001c0098005085a15642ad855d0aae155421e8495092e129c28e85f70bea17c400b80210072012c1818309061a0c7419082c50922124c1dc83bb05f20bf40f381e9065607ac0f781f3067207e41008209042208641a6822706b608bc3a281df03c20f1c3a48753082a10dc16786930176038415d80c101ce0a7c0468093018a0a6c31f829509ea11341e483a5050e0e5c13c827104d20e1c129824b04861d5431d82e907fa0fe4188836906d60904118836304920ddc1ae830f04a20c5411483850bd214ac29d834f04ce0d1c1c78307063613c42b086b90e0605ac0bd815c8eab00040058009002a000c00380130022156c2ae85570aaa125424b84a70a3a17dc2fa85f1002e007c0f2804b06060c24186831d06420b14248849305f20bf40f381e9065607ac0f781f3067207e41008209042208641a6822706b608bc3a281e105b6178c0ec82cd07be1d2c188836906d60904118836304920d74187825104520d541c2834f0616099c1a3851304de0c1c13b851b09e20e5436d828503320e8c0d183ab02fe0c8c2d186bc8ea700040058009002a000c007800700260014008842d0ab615742ab843d092a125c28e85f30be2005c00f802503ca00dc01e803f06120c3416282ed0e8a078416d85e303b218bc035809f018603a404480c101ce041c027805300be0184033808d01c203f435286930d2a11741778449084e1094254843b0c860c4424582d308fa0db4119835f0ea21d3c16683df0d1a0b9c3a9834f06ae0c2c28a85130db605040cc8151034604640bf86bf09461af23a9c0010016001c00980110aaa125424b84a7002e07940258303058a124424982f905fa079c0f4832b03d607bc0f9833903f2080410482110e8a078416d81d904360d1c1098307041613f427884f304061af41a081b5060a071427584df03521b223a7c001006a00dc01e804b05da0ee41dd863b0d0e0ff417386810e9e0b9433c47518002002c00e804b09260b2c31a474f8002002c00380130aba155c018804b09260b84336474d8002002c0048015000e004c0028011085a15642ad855d0aae155421e8495092e129c28e85f70bea17c400b81e500960c0c184830d063a0c84162849109260ee41dd82f905fa079c0f4832b03d607bc0f9833903f20804104821104320d34113835b045e1d140f082db03b210c421c83d10d2602ec15d80c1053e0234049829b052a0e94143839704f209c4134838704a6092c121874d0c760ff41fc831106d20dac120823104920ddc1ae8251062a08a41aa83850a560d3c185826704361454289838f04260c6c105855f040607ec1a0833b060a0ccc26883010d86128c28881a90d6a07140da474d8002002c00480150006001c00980110ab2155c2aa8495092e129c28e85f1002e007c0f2804b06060c2418682c50922124c17c82fd03ce07a419581eb03de07cc19c81f9040208241088219069a089c1ad822f0e8a078416d85e303b20b341ef874b06220da41b58241046209241ae825104520d541c2834f0616099c10d85150a260e3c109831b0416157c10181fb06820cec182833309a20c04361851903021b6c0d181988e970004002804b07720f3421d86628e8f00040058009002a000c0038013000a10b42ab8555087a125424b84a70a3a17c400b801f00960c0c184830d058a124424982f905fa079c0f4832b03d60bfc19781f5067607ec101820b0426086c1a7822906ba08c43a382cd0c7a01c406c80fb0112039c083805100a6015c06180c501ea18e42db874b0c5e10c421c86928e970014008842d087a0084012804b0e8a077c1e38415086e0b3c31f8697079212a432182d30ca51d1e000800b001200540018007002600442ad855d0aae1554253851d0c2a17dc2fa85f1002e079401b803d06060c24186831d0642012416282ed0e8a078416d85e303b21d1c3a5843306220dac121824b04a60974133826f04ee0e5414283a305260a643a6846908d616dc19383b5076e0adc14d868b052a0b9c1d28287072e09e4138826904be0954126824506da08cc1af822b06ae0d44185821d0a2a144c10a820d040a07f419e83350602128c28885190d7a1b6c0bf81a303311d36000800b00120054001800700260014008842d0ab615742ab843d092a125c28e85f70bea17cc2f88017004200940f2804b061a0c741908049058a124424982c3053a0a5c1d38289073209ec139826b0e8a077c0f082db078e178c0ec83190c721d041c4838700a2022c251825504d20224060824d04e201ac03980830156091413c862f06da0e5c20a8437059e18fc1198365050e1a5c27a844d06be0c3c1d284a906ae0eb4321830b06460b4c28985110c42168c37086bd0332068c0bf474b8002002c0018005085a10f400b804b058a124424987490e9618e4028808900d6020c31784370d251d2e0048003007a0bb4234846b0d111d26002842d087a005c16280df01fe039c08380c301ea18bc21b86928e8f0004005800900060014216843d007a012c1768491092610c421c8693010603d4044810700a203fc31c846908d61a223a2c1dd03b5) (ReplayFast.packedGroup 5 0xb241e0874d04aa0934122823d046a0d8428a84f906160c141ac834106a2080c10e820b042a084c106821b040a0d3c1a1835706760d7c0fa8233065e0db417f831107c20fe43a5863301260304051474d8012005400380130ab6157430a85f70bea17cc18e832100920b0c14e8297074e0a241cc827b04e609ac12f838904d20c6413885b704f20c9c1cb83b7050e0a6c14a83a48e8f00040058009002a000c0078007002600142ad855d0aae155424a8497094e14742fb85f50be617c4017804b06060c24186831d06420124248849305860be417e829d03ce0a5c0f483a706560a240f5839903de09ec0f98273067209ac0fc82010412084410c834d044e0d6c117874503be07843a384a107960c641c48255049a09143a68749086a10cc16f831106d20db4120823304920d7c128822b070a0d44133821d04de085413b820d072a081414281fd07460cf414982990eae128c3ac851509fa13e41858357069e086c1a38213060e082c20b820306820c1421b87548eb300040058009002a001c00980110ab215542b18495092e129c28e86150bee17d42f985f1002e0794019803d001a012c1818309058a0bb42488493079a0be417e81e70e8a078416d85e303b21d641a7821b0426082c10181fb067607d43a981f107fa0b8c0f6832d06520bec26e84a50d6604dc0b48191034e05440bd81a3038a04b40ac815f02c605940bf81b903861c6c38886bd0bca17ac2af873d0eb61cfc2d186190dc61c723adc01103ca1d140f082db0bc6076428c86da8eb300040058009002a001c00980110aae158c24a84a70a3a17dc2fa801703ca0034025830d058a0ee43a281e105b6178c0ec822906ae0d74185823106ca144c288851906d60c3c36d8373028205bc0dc831302a205ec0e28527022e04b40a98155034e1aac38d86b309aa17942af86ad0d951d5e000800b001200540078007002600442aa8495092e129c2f985f1002e0794025830306120b14248849305f20bf40f381e9065607ac0f7874505b6076418086bf06660cd408c833b03e205440fd81ed026e080c196820b0652084c17d821b09ba0d3c35983570a1e0c2a3aac0010016002400a800700260014008842d0aaa10f424a8497094e18542f8804b06060c24248849305f20bf40f381e9065607ac0f781f3067207e4100820904221d140ef81e1078e145427a84fd061618fc1ab8073018a0a941a7808901ce0ed41a3805301c20c9c183869708fa12a432147538002002c0048015000e004c00885570aaa125424b84a70a3a17c400b81e500960c0c184830d058a124424982f905fa079c0f4832b03d607bc0f9833903f2)) (q (ReplayFast.packedGroup 4 0xccc27584df09a20cbc18086c305fe128c09d816d09420f841e5815102f618cc08b812d02a6055403680a301aa03b408486ab0e361ab404480c101ce041c08a82d50bca1b2c027805300be0184033808d019e03fc08884b30d4a1a4c22e8449084a190c245847d0ea21d3a3a6c0010016002400a8003001e001c0098005002210b42ad855d0aae125424b851d0bee17d42f9801b03ca012c186831d0642124424983b905f20bf40f381e9065607ac3a282db03b21d1c21782c90e9a095412682450e960c441b6823306be08a41ab835d061608c4289836b0486092c129875b065e0bfc25083e1063218cc1c382a104d20a7c138829b04f20a541cb83a5050d1d6e000800b0012005400380130022155c2aa84a70a3a17c400b81e500960c0c184830d058a1d140f082db03b21d1c1e0874d04aa093412287490e960c441b6823306be08ac1a8821d042a083410281fd067a07d419a833b06020d0c28883050eb613ac26881990d86068c0c0474b8002002c0048003000a10b421e804b0922124c3a3842f08761a5404180bb0112030402880930e9611a41fc86388e9300040058009002a001c0098005085a155c2aa8495092e129c28e85f10036012c1818309061a124424983b905f20bf40f381e9065607ac0f781f306721d140f08747085e) (q (ReplayFast.packedGroup 2 0x54001800f000e004c0028011085a156c2ae85550ac610f424a8497094e14742fb85f50be2005c00d802703ca0034025830306120b14248849307720be417e81e703d20cac0f581ef03e60ce43a281df03c20b6c2f181d90e8e10bc16483c1079e1d243a6834f0436084c105820303f60d0419d830503ea) (ReplayFast.packedGroup 0 0x800b0012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_33 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_33).2 = 0x2001000000001000000000001200408110020082000000010400800041004240 := by rfl
theorem last_33 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2001000000001000000000001200408110020082000000010400800041004240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_33 ok_33
set_option maxRecDepth 65536 in
private def pr_34 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xc441b4836b06e20d8c1258379061e094c18a83870bd214ac13483910636157c2b0871d0e0606c40e281ba8e97002400a80070026156c2ae843d0c2a07943a282db03b212f403380690d521a923a3c00100120054001800f000e004c00283bd0ab6157421e86150bee17d42f981e5063a0c8402482c3053a0a5c1d38289073209ec139826b0e8a077c16d81d9097a1d1c25083cb06320e2412a824d048a1d2c3a984490e9a01ac044804d00ce01a431886a508fe1aa23a9c009000e004c002842d0ab6157421e802d0ea610d416e869301060224033874908fe1a923a9c0010016002400a8003000e004c00283bd085a156c2ae85570aaa10f424a8497094e147430a85f1002e00840f2802f008a012c17c830306120c340f381e9058a124c1dc83bb05fa0cac0f581ef03e60ce40fc82010412084410c834d044e0d6c117874503be078416d83c703b212e425b84bd0c62013405080eb01120304083806b00de01cc03a80830136041431d86410d261a9421483fd0862104416f83110c5e1aa41b4836d059e18fc17a8487090a08cc27a835f04560d4410e8215041a08140fe833d0ea60c4c1b9875106d61d54118830b06ba0d523a9c0010016002400a8003000e004c1de85570aaa125424b84a70a3a17c400b81e500960be41818309061a079c0f482c509260bf419581eb03de07cc19c81f9040208241088219069a1d140f082db03b21d4c3aa830b06aa0d5c1ae834f04620d941a3836b061e0c1c121852709e213cc12583790d560e0418a8117062e150c295815102721ae23aac0010016000c1de8495092e012c17c81e709260bf4288850f06020bec19a832903e207b419647538002002c0048015000e004c2ac855b0aba155c28e85f70bea17c400b8309061a0c741908049058a0b0c14e8297074e0a241cc827b0ea60d3c114835d04620d941b5830f0486149c125837904a60e0418a8387062e150c134852d0d7a0e440da831b038a15840d586e68e9700040058009002a000c0038013000a00441de842d0ab615742ab8555087a125424b84a70a3a18542f88017003e00840f2802f008a012c17c830306120c340f381e9058a124c1dc82fd065607ac0f781f3067207e41008209042208641a6822706b608bc3a281df03c20b6c1e385e303b212e425b84bd059a0f7c3a58631009a028406980eb01120304073810700d601cc03a80830136032c06881050c821a9421d831106d20db4119835f0e9a1a4c21882df0c5e0b3c31f84f507921d3c35482f5090e1d441898753069e08a41ab835d061608c41b2851306d60c3c121852704960e0418b853f0a5a1af409c817f02a2068c08b81990d56142436d47538002002c0018007002600441de8555092a125c253801703ca012c17c830303ce07a4162849305fa0cac0f581ef03e60ce40fc8201041208443a282db03b2086c1a38213060e082c27884f3040607ec19d81f5066607c418081ed0a1a0cb436a832902420bec0a884dd026e1aca3a8c0010016002400a8003000e004c1de85570aaa125424b84a70a3a17c400b81e500960be41818309061a079c0f482c509260bf419581eb03de07cc19c81f9040208241088219069a089c1ad874505b607641b8837304960dac1c0823106c60c5c1ae830f0a7e14b411483550d7a0d3c1858139068e054418381210a3613cc36a474f8012001c00985570ac610f401381e50e8a0b6c0ec84b70902123c34782d50ca91d3600b82c5087210dc317474b8012001c0098005085a156c2ae843d002e00b4162843505ba1d2c23f86a500ce022403580830d2610e421b862e8e970014216843d002e00f416282ed0e920224035807f01061a343498423086e18ba3a4c001001200540018007002600141de842d0ab615742ab843d0c2a00ac0f2804b07721d140ef82db078e076425c84bd00b6017403380690d4a1aa422484470d2619a405d82d90cb2030421d808f0c811d1e000800b001200540018007002600141de842d0aae155421e8495092e129c28e85f1003e00b402582f906060c2418681e703d2124c17e832b03d60bfc19781f5067607ec101820b0426086c1a7822906ba08c43a382cd0c7a01c407d8089020e0134028805d01ea18c431c843505ba11ac2328693084e19a23a3c0010016002400a8003000e004c00283bd085a15642ad855d0aae147430a85f70bea005c01081e5005e00dc01e804b061a0c741908049058a0bb4249874503be078416d83c703b212dc3a387490c6201340508089018201cc03f808b0c7211a423585b70d121a2c19383f108660b7c17383b70c5e0c4414d8437059e18fc1b5829509ea113412183a504960a1c129839704ba09e41338271071e09bc134831b04ee097c2f5839504aa0a1412683a3048a0dcc1d5836d06260c8c119836506be0c3c1ab85ab0a4e0c2c376862103561ccc0e281be8e9300040058009002a000c0038013000a0ef4216855b0aba10f430a81e5005a012c249874505b6076425e843505ba1d2431c80510116042c04480c1022a020c05f81130d261a94224847f0d511d260048003000e0014216843d007a0bb4234846b08ca1a2403f80ff0112041c02e80f50cd2109c34947478002002c0048003077a00f402582ed092601ac061808901ce013402880df0c6218e421a846908d61a223a2c1dd03b5) (ReplayFast.packedGroup 6 0x15742ab8555092a125c253851d0c2a17dc2fa85f30be200f401f804b05f20c0c184830d063a0c840f381e900920bb424982c305fa0a74195829703d60e9c0f7828903e60e6419c827b03f209cc100826b0412084410c834d044e0d6c117874707a610bc1df845d05de11243a9846b06320e2412a824d048a1d5c2068481064e1a941db806702260a6c0448115052a01fc08583a50d0a18e414383f9072e0c4413c836904e209a41c382530496090c1b8836b0e920c4a3abc0010016002400a8003000e004c0028011077a15642ad855d0aae14742fb85f50be2012c184830d063a0c84024849305860a7414b83a705120e6413d874503be1d1c1e987570112014431c83cb0eb20c441b6823306be08ac1a8821d042a0834102875506261d241b582430496094c1c3826904e20e4413c831b072e17941438751074a0a8c14a829f05351d561b987548eb30004002842d087a012c1dc83bb0e8e10bc1df83f9087618ec34a808d018202ea3aac0010016002400a8003000e004c00883bd0ab2156c2ae85570aaa125424b84a70a3a17dc2fa85f100960be41818309061a0c7419081e703d2012424982c305fa0a74195829703d60e9c0f7828903e60e6419c827b03f20804104821104320d34113835b045e1d140f0874707820f3c1b4836b06e208c41b1824b06ba0c3c129838104520d541c38317069e0c2c134852d0a5e086c28a839104260c6c105855f04061d541a083048eaf00040058009002a000c0038013000a00441de842d0ab2156c2ae85570aaa10f424a8497094e14742fb85f50be2012c17c830306120c3418e832103ce07a4024849305860bf414e832b052e07ac1d381ef051207cc1cc833904f607e41008209042208641a6822706b608bc3a281e10e8e0f4c21783c1079e01bc04186950ada12b421d831106d20db4119835f04560d4410e8215041a08143a8831306e20dcc125836b04a60e041188363070e0c5c1ae830f04d214b4297822906aa0e441a7830b0636086c28a855f04261d54105830504060d023a8c0010016002400a8003000e004c00883bd0ab2156c2ae8555092a125c25385f70bea17c401c804b05f20c0c184831d0642079c0f4804909260ee41dd82c305fa0a74195829703d60e9c0f7828903e60e6419c827b0e8a07843a383c1077e1d241b582430496094c1c08387062e09a4296853104e20e4413c831b072e17ac2af8287074a0eb419185a10b4e1d5418283410686080c19d820b03ea084c197821b05fe0d3c31d835705d20c2c31087508eab004400b81e500960b143a282db03b21d1c1e084df09a21b14355813b02a2045a3a8c0110e8a07842f187330e7a05dc0bd81648e9300040058009002a000c003801300220ef42ab8555092a125c253851d0be2005c0f2804b05f20c0c184830d03ce07a4162849305fa0cac0f581ef03e60ce40fc82010412084410c834d044e0d6c3a281e105b607643a383c1079e08c41b1835d061e08a41aa8527069e0c2c10d85150a26084c105820303f60d0419d8305066613ac26886c5060204ec2518151022e1aaa3a9c0010016002400a8003000e004c0028011077a10b42ad855d0aae155421e8495092e129c28e86150bee17d42f985f103ca00dc01e804b05f20c0c184830d063a0c840f381e900920bb424982fd065607ac0f781f3067207e41008209042208641a6822706b608bc3a282db03b212f43a383d3085e0efc3a983130e9a0c643a5808900fe020c34486870d2a0b9c201856d08760c441b48241049209441c2826704de09dc1ca828507461d2414d829f076e0b0435483268e9300040058009002a000c003801300220ef42ac855b0aba155c2aa8495092e129c28e85f70bea17c400b804b05f20c0c184830d063a0c840f381e9058a124c17e832b03d607bc0f9833903f20804104821104320d34113835b0e8a07843a383cf052a0eac1d28323050e17b41cb827904e20e3c134831b070e157c129824b06ee090c18a836b06c60c3c29385610dd21c740b8817b02c51d36000800b00120054001800f000e004c1de855b0aba155c2aa8495092e129c28e86150bee17d42f8803d00960be41818309061a0c7419081e703d20bb424983b9079a0bf419581eb0e8e10bc1df84690b6e12842328689064e0bfc05c82b7065e03041da81f501260a6419d865d052607ec18883a304060a141058395042609dc10d826f069e099c114825d06ba094c118824b04860daa3a9c0010016002400a8003000e004c1de855b0aba155c2aa8495092e129c28e86150bee17d42f8803d00960be41818309061a0c7419081e703d20bb424983b9079a0bf419581eb03de07cc19c81f9040208241088219069a089c1ad822f0e8e10bc1df875308d216dc2328689064e02e415b80c1076a024c14c865d05260c441d18369050a0dc41ca824b04ee094c137826704b91d4e000800b0012005400180070026001400883bd085a15642ad855d0aae155421e8495092e129c28e85f70bea17cc2f88037007200f402582f906060c24186831d0642079c0f4804905da124c16182fd053a0cac14b81eb074e07bc14481f307320ce413d81f904e608041358209042208641a6822706b608bc3a281e10e8e10bc1e783bf06320e2412a824d06e61d2c044807f01061a24343869505d20b9c201856d0876)) (q (ReplayFast.packedGroup 2 0xef4216855b0aba10f401b803d00960bb424983b907761d140ef874707a610bc1e783bf0ea61a4c04180bb01c203d404480c101ce041c028805900ca019c04680cf01fe1d3431c86a507961d3c31d874b0d0e0ff4244848705ce1a023a6c009000611ac3a647538002002c00480150006001c00983bd0ab6) (ReplayFast.packedGroup 0 0x800b0012000c0038013000a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_34 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_34).2 = 0x2001000000001000000000001200408110020082000000010400800041008240 := by rfl
theorem last_34 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2001000000001000000000001200408110020082000000010400800041008240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_34 ok_34
set_option maxRecDepth 65536 in
private def pr_35 : ReplayFast.Prog := (q (ReplayFast.packedGroup 1 0x17d42f985f103ca003402583b90e8a078416d85e303b2136c26684cf09a61afc08c819302a2068c09a813d03121ab438d85e50abe1b2a3a2c1dd03b5) (ReplayFast.packedGroup 0 0x10016002400a800f000e004c0088563092a125c253851d0bee))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_35 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_35).2 = 0x2000000000001000000000001000808000000080000000000000800000000200 := by rfl
theorem last_35 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000001000000000001000808000000080000000000000800000000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_35 ok_35
set_option maxRecDepth 65536 in
private def pr_36 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x19058d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_36 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_36).2 = 0x800000000000000000000000000000008000 := by rfl
theorem last_36 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000000000000000000000000000008000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_36 ok_36
set_option maxRecDepth 65536 in
private def pr_37 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xbfc19881f7067a07f4102820d042a08741a8822b06be08cc11d82430496094c12e826704de09dc1ca828507460a4c14c8747059a18f403880a70112030402880930c7211a42db8465064e0edc14d8295074a0a1c1cb827904e20e3c134831b04be09541268245047a0db411a836706220d8432e835905be0f9c185830f0c3e145436e858d0e4606e40e281b28e8f002400a8003000e185401481e5007a012c176874505b607643a382d707a21d243a784bf098e1094222841f0e9a11a423585b70d120c9c15b83b48e9b00040058009002a000c0038013002215642ad855d0aae179c30a802b0096124424983b9079a18e43a68051011603dc08580890182041c08a807900f6020405f80f10226195c34886a50d5211fc209865d05b2196a3a3c0010016002400a8007002600442ac855b0aba155c24a84970a3a179c2fb85f50be617c400b81e500960c3418e832100920b14248849305860a7414b83a705120e6413d827304d61d140f082db0bc607642bf874706321d041c38389094609a412a8391049a0c6c12285eb0abe08f411a836706c20c3c1ac858d0616187c28a85190a221b840b78199037205ec0d181c502c605fc0d9871d0d7a14dc3914747801200540018007002600442ac855b0aba179c30a85f70bea005c0f2802f006e00f418e832100920b14176874505b607642bf846908d616dc19383b5076e0adc14d868b0d120a5417382df074a0a1c1cb827904e20e3c134831b04be0954126824506e608f41b6836706220c3c1f6858d0626164429387210dda06840d181848e9f000400480150006001c00980050022156c2ae86150bee17d40f2804b063a0c8402483b9079a1d1416d81d90e9e1d1c25484c90e9a11a42db8465064e0ed41db82af0536198414a8311074a0db41438245072e093413c825504e209a412f474f8002002400a8003000e004c00280110ab6157430a85f70bea0794025831d064201241dc83cd0e8a0b6c0ec84ab09961d3423485b708ca0c9c1da83b7055e0a6c330829506220e941b68287048a0e5c126827904aa09c4134825e8e9b00040058009002a000c00380130ab615742ab85f70bea17cc00b802b005a012c18e832100920b14248849307720f34161829d052e0e9c144839904f609cc13583190c720e24028808b01ee042c12a80890182041c08a824d00d601ec05980f10226091431786a506da1d24188865f05b2196c23f82dd083219923a3c0010016000c00380130aba1554025849109261d140ef81e10e8e18e43a680d70e9e039c27680c70c891d1e000800b001200540018007002600442ac855b0aba155c28e86150bee17d400b802503ca00bc01b803d061a0c741908049058a0bb43a281e105b6178c0ec857f08d211ac2db8327076a0edc15b829b0d161a2414a82e705be1d241d28747050e0b4c1cb827904e20e3c134831b04be0954126824506e608f41b6823506ce0c441b0830f07da0d642c683130616149c30f85150dc21bb40cc81a303091d36000800b0012000c00380130ab615740258491092618e4045810b0182045405581130d4a120c23e86428e9f000400580090006001c00980050022156c2ae8017008e012c162849109261d140ef81e10e9e18e43a680510116042c2568089018204543a5806b010e02b408984e509ea194431786a505ee122422d84510d451d3e004801500061854012803d05da11a423585b7064e0ed415b86890e921d1c169874e8e9b00040058009002a000c00380130ab615742ab85f70bea17cc00b802b005a012c18e832100920b14248849307720f34161829d052e0e9c144839904f609cc13583190c720e24028808b01ee042c12a80890182041c08a824d00d601ec05580b301e2044c122862f0d4a0db43a484830622190c32f848b05b2196c16e84190cc91d2e000800b0012000c00b8025007a012c16282ed0922124c3a582d30e9e18e4028808b01120304035807f015e18bc329874909161a1c22883f30e991d3e00480150006185400b803d058a0bb4234846b0b6e0c9c32983b500ae0adc044868900d61d24317474b801200540018615007a0bb43a387490e9611441f9874d08d211ac2db8689064e0adc1da474d8002002c00480150006001c00980050ab2156c2ae85f70bea17cc025831d06420124248849307760b0c14e8297074e0a241cc827b0e8a077c0f083c7063218e41c3805104d202241c88077010a0c6c32385eb0d311d2e000800b0012000c00380130ab6157401e804b05da1244249874b0c720144045810b0112030408a807f0156044c3438643091a1a923a5c009002a000c30a803d05da11a42db8685064e0adc1da47498012005400180070026156c2ae86150bee17d42f9803d063a0c8402482ed05860a7414b83a705120e6413d827304d60fc41f3831106da0914126825507120c64234846b0b6e1a2c19382b707691d1e000800b001200540018007002600442ac855b0aba179c30a85f70bea005c0f2802f006e00f4020804b063a0c8402482c505da1244249874505b607642bf862f00d6030c04480e700a2014c06f86390c8611a423585b705e210ac344868b064e0b7c17383b705360a541d28287072e09e4138838f04d20c6c12f8255049a09141b9823d06260d9c187858d0a4e1c8437681a1034606123a2c1dd03b5) (ReplayFast.packedGroup 6 0x1d140ef8319070a0e241338255049a091411e823506c208b41a9874b0e8e08cc1af835706161d3c16685110e820f2c3a447478002002c0048015000e004c00285590ab615742ab8555092a125c253851d0c2a17dc2fa85f10032007c02582fb06060c24186831d06420124248849305860be417e829d03ce0a5c19483a7065a0a240f6839903e209ec0fa833b03f6080c105821304360d3c3a281df03c21d1c163823b06da090c1b983110496094c1c3826904e20e4413c831b072e17ac14383a5052a0eb414d829f076e0abc15b82c1064e1d441e58749059a1d3c185835706b20d7c1a88367043a0d2410a820d040a07f419e83350602128c3a983e7061e16343a647538002002c00380130ab6155c00c802b009612441dc83cd0e8e0b1c32e82d90ea611fc318865b0142030404847538012005430a81e5006e00f402282ed0e8a078416d81d90e8e12f426286a90d1a122417a848505ce0c8c18386230b4216bc28684f30e721b540a6815102411d46000800b0006006400f803d00960bb424884930e8e0b1c31c8051011602240608071014218c41f6847f0d120b3431e474b8002002c00480150006001c00980110ab615742ab8555092a125c253851d0bce18542fb85f50be617c400c81e50072011402582fb06060c3418e83210092124424982c305f20bf414e81e706520cb40f6874503c20b6c2f181d90e8e12f426282c705d21d2c1af823304760db4121831104960de41fc83ff04a60c5417f86390e820e1c2f483310116042c251826903ee030408a8271067a028405f811304f207f431886a5072e081423f8287041a1aa41d2821509120bd424283ad06960c8c18386230b421434279873d0daa053c0a881208e9700040058009002a001c00980110aaa158c24a8497094e14742f385f70bea17c40f2804b05f60c0c184849109260be417e81e706520cb40f681f103ea0cec0fd82030416084c10d834f0e8a078416d85e303b215fc115835706a20c2c10e861f0a2a0854106820503fa0cf419a83010a221b740a0816f02a205ec09681650e3617ac39e47478002002c00480150006003c0038013000a00442ad855d0aae155424a8497094e14742f385f70bea17cc2f881e50072012c17d830306120c3418e83210092124424982c305f20bf414e81e7052e0ca41d3832d051207b41cc81f104f607d4139833b04d607ec101820b0426086c1a7822906ba08c411c8241049209443a281df03c20b6c2f181d90afe1d1c25083cb06320e141c4826704aa0934122823d046a0d843a5874905d20ff41fc831106d60db4121823306f20d7c18a83570bd20c2c30f85150e7a053c0b2815102f604640b786bf0a221b723a4c0010016002400a80070026156c2ae85570aaa125424b84a70a3a17dc2fa85f100960bec1818309061a0c74190849109260ee41dd82f905fa079c194832d03da07c40fa833b03f6080c105821304360d3c31d82a3053e0a6c14a83a5050e0e5c13c82710e9209a41c382530496090c11d823306be08ac1ab83510616087428882150602083419a820503fa0cf23a5c0010016002400a8003000e004c00885590ab615742ab8555092a125c253851d0bce18542fb85f50be2005c00f802903ca003402582fb06060c24186831d06420124162849109260f3416182f905fa0a740f3829706520e9c196828903da0e640f8827b03ea0cec0fd82030416084c10d834f0e8a078416d81d90afe0b341ef874904f20e5c14383a5052a0a6c14f83b705520abc15b82c1064e120c3a7830b06ae0d641af835104660d9c10e834904760db410a824306e60c44106824b040a094c0fe8343070e0cf4134833507220c0418d84cf094617ac2af874b05ae0f4418284f90b161b140b681a902f607140ac8163036a1c7435e86b50a721b8a3a5c0010016002400a800700260014008855b0aae185400b802b00960b1424883b9079a0c3c2c6874d0cba198c16c84a909561d2c3218415088a18bc354806b08fe022402d865a8e97002400a86150be6005c01281e5006e00f416282ed0e8a078416d81d905a611f424583070d1a13f427982e70d7a04e40a88117023604ac35586c10a4e14bc38c474d8002002c00480150022125428e85e70bea17cc01581e5005e1d1416d81d90afe0b7c1f683130b22149c390814b02a2048c09286f305b21bba3a7c0010016002400a800f000e004c0088563092a125c253851d0bce17dc2fa85f30be2005c0f2803d058a0bb43a281e105b6178c0ec857f0c3e145436e814102de06640a8817b03460464096815f02ca05fc35f871b094617ac35a873d0a561c423a4c0010016002400a800f000e004c00885590aae155424a8497094e14742f385f30be2005c0f2803d00960bec1818309061a0b14176849109260be417e81e706520cb40f681f103ea0cec0fd82030416084c10d834f0e8a078416d85e303b215fc138838f04d20c6c1c385eb04a6092c121823b04660d7c1ab830b0c3e145436e814102de06640a8817b034604640af816502fe1afc39e84a30e2214ac35a47478002002c00480150006001c00980110ab2156c2ae85570aaa125424b84a70a3a179c30a85f70bea17c400f81e5005e012c17d830306120c3418e83210092124424983b9079a0be417e81e706520cb40f6874503c20b6c2f181d90afe)) (q (ReplayFast.packedGroup 3 0x147430a85f70bea17c402582fb06060c24186831d06420124248849305f20bf40f38329065a07b43a284690b6e128419382ff076e0cc414d81f7052a0cf41d281fd050e08141cb820d04f20854138821d04d20d4412f8255049a091411e823506c208b41ac83530616087c3a782170a22083c1808207066e07fc19f47458002002c0048015000e004c002855b0aba155c2aa8495092e129c28e85f70bea17cc2f8801f00960bec1818309061a0c7419080490922124c16182f905fa0a740f3829706520e9c196828903da0e640f8827b03ea09cc19d826b03f6080c105821304360d3c114835d046208e4120824904a2) (ReplayFast.packedGroup 0 0x800b00120054001800f000e004c2ad855d0aae155424a8497094e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_37 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_37).2 = 0x2002000000001000000000001201008110010082000000010400800041010240 := by rfl
theorem last_37 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2002000000001000000000001201008110010082000000010400800041010240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_37 ok_37
set_option maxRecDepth 65536 in
private def pr_38 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x145439082130342082c0d1820303020d0436283048e9b00040058009002a003c00380130022155c2aa8495092e129c28e85e70be617c40f2804b06060c24186849109260be417e81e703d20cac0f581ef03e60ce40fc82010412084410c834d0e8a0b6c0ec857f04860dc43a6836b062608c42c8835d0e420d540a5830b02a2144408c86be8ea300040048015000e004c2ad855d0bee17d4025831d06420ee41dd824b06f2094c18a838707fa09a431d8271054609e414f839705360a1c14a83a48e97001c00980110ab2179c00b804b058a0f3c29d85610e3a1bac0b1817b02e11d36000800b0012005400380130022155c2aa8495092e129c28e85e70be20794025830306120c34248849305f20bf40f381e9065607ac0f781f3067207e41008209042208641a6874503c20b6c2f181d90afe090c1b8836b062608c42c8835d0e420d540d9830b038a187c28a81b90db91d26000800b001200540038013002215642ad855d0aae155424a8497094e14742f385f70bea17c401c804b06060c24186831d0642124424983b907760f3c17c82fd03ce07a419581eb03de07cc19c81f9040208241088219069a089c1ad822f0e8a078405182a101820a7c046829b0c760a5417483fd07f20e94188828706d20e5c120827904e209a41c3825304960ddc121831506d614ac1b1830f0a76158438e8703036207140dd47478002002c00480150006001c00980110ab615742ab85550ac6125424b84a70a3a18542fb85f50be2005c00f81e500960c0c184830d063a0c8402482c50922124c1e082f905fa079c0f4832b03d61d140f082db0bc607642bf82ff065e07d419d81fb0406082c109821b069e08a41ae82310e8e0f8c166874908d216dc2328327076e0a6c14a83a5050e0e5c13c827104d2097c12a824d048a1d34119835f04560d5c1a8830b043a187c28a82150dba08340a08199040a05440d18343025a0604182871b09d6162c362474d8002002400a80070026156c2ae85f70bea012c18e832107720f3411d836d04860c44125865d04a60abc12e83b504ce0a64137829304ee0e8c14283948e9f00040058009002a001c00985570a3a17c40258309061a0f041e7858d0b160c3c182836706860d7c102822b041a0d4410e82148e9300040058009002a000c00380130022156c2ae8557092a125c28e85f70bea17cc2f881e500960c24186831d06420124248849307820f3c161829d052e0e9c144839904f609cc135874503c20b6c0ec83190c721d041c48051011603dc08584cf0946095404480c1020e0454126807b00fe02fc0788113048a1a9411e8483046a0d843a483110e9e157c3a6830f06ce0d7c115874b06a2162c10e8305042a0d0c10682048e9f00040058009002a001c00980110ab2156c2ae85570ac6129c28e85f70bea0794186831d06420124161829d052e0e9c144839904f61d140f082db0bc607642bf831b0e360e44096826902a20e1c0a082530496090c11d823306be0d5c185861f0a2a1b723a6c0010016002400a8007002600442ad855d0aae125428e85e70c2a17dc2fa85f30be2005c0f2803b007a00340258309061a0c741908049058a0bb41dc82c3053a1d140f082db0bc607642bf85eb0abe16343a5835f046608ec121824b06f2094c1c3826904e209e41cb8287074a0eb43a681a3031e06540cb819f03421ab4365850b0af2135436087290e420bac311861f0b0a0c8c185871909120d6429f852f0d520d44355847d0692045c183815109fa04e435e474d8002002c0038013002215642ad85570bce005c0158037007a012c16282ed09220ee41e6874503c205fc0c5871d0ac20c541ff865d05b2196c23f868d05ce114c35e85a106451d2e0048015002217c400b81e500960c2416283c10e8a078416d85e303b215fc115835706a20c2c10e861f0a2a1b7410a8199041a068c102818106861b1418247498002002c0048015000e004c00885590ab615742ab851d0bee17d42f8801703ca012c184830d063a0c8402482c507820f3c161829d052e0e9c144839904f61d140f082db0bc607642bf836b06da090c119836504960d7c187825304560d5c1c38351061609a410e861f0a2a1b741c8821503320c6c10681a30abe1634102818106861b1418247478002002c00480150006001c009800500220f0c2ac855b0aba155c24a84970a3a179c2fb85f50be617c40f2802f00960c3418e83210092124424983b9079e0b0c14e8297074e0a241cc827b04e609ac3a281e105b6178c0ec857f0e8e0c441b582430496094c12e826704de09dc1ca828507460a4c14c8749063218e43a0838707120144134825501120e44126806d063609141b9863306da0b7c1f4823306ca0c4c1af830f0b220d5c2c6830b0e42187c28a851103661b740e281b88e93000400480150006001c009800500220f0c2ac855b0aba179c30a85f70bea005c0f2802f006e00f4025831d0642012416282ed07720f3c3a282db03b215fc234846b0b6e0c9c1da83b705420adc14d86330d160a5416f83e905ce0e94143839704f209c41c782690636097c12a824d048a0dcc1b6831306ca1644187858d0a4e1c8437681a1034606123a3c0010016002400180050786012c248849307720f341f2863300da028c04480c100a2024c31c846908ca19723a2c1dd03b5) (q (ReplayFast.packedGroup 5 0x124248849307720eec1e083cf05860be417e829d03ce0a5c0f483a706560a240f5839903de09ec0f98273067209ac3a281df0e8e0efc3a6858d0b160c3c18283410406082c109821b069e08a41ae83650476090c125825304ba099c1378277072a0a141d1829305321d2c18c8389070e0954134824d04e2091413c823d06da0e5c3a78311050e0cec1d281f5052a0cbc14d82ff053e0f2c1fc82a30c751d2e00480150006185401e82ed0e8e0efc1eb846908d616dc3448327056e0ed23a6c0010016002400a8003001e001c00985590ab615742ab85550ac6125424b84a70a3a18542fb85f50be617c401e804b06060c24186831d06420124176849109260b0c17c82fd053a079c14b81e9074e0cac14481eb073207bc13d81f3067207e41008209042208641a68747077e0f5c18d871b072204b40b0818904d205440bd81a3028205cc0c9819b0d7e1d44185835506ba08c411c82410492094412d8265071a09dc1ca828507460a4c14c87490e9a092c1298387063211a423585b70d120c9c15b83b48e9b00640f2804b079e1d1416d81d90e8e0f4c163824306e208ec18983650b220c3c2c485270de51d26000800b0012005424a851d0bea17cc01582d90ddd1d1e000800b00120054001800f000e004c00283c30ab2156c2ae85570aaa158c24a8497094e14742fb85f50be617c4025830306120c3418e83210092124424983b907760b0c17c82fd053a079c14b81e9074e0cac14481eb073207bc13d81f304e60ce413581f9040208241088219069a1d140ef874709420f841e58319071209541268245047a1d2418d871b072204b40c4826902a2068c1c381410326094c35f824b04861d44185835506ba08c41b5831107ca0fe4319863b014603040464751802207943a281e105b6178c0ec857f0c3e145428c86e08e9300040058009002a001c00980110aae155424a8497094e14742f8801703ca012c1818309061a0b14248849307820f3c17c82fd03ce07a419581eb03de07cc19c874503c20b6c2f181d90afe17ac2af87490b1a162c3a7830f060a0cec1b3834106660d7c10183010416128c109821b069e08a41ab835d06160d9430f85150a32144411d86e1048606643a881a30a5605fc35a47498002002c0048015000e004c00280110786155c2aa8495092e129c28e85e70be2005c0f2802f00960c0c184830d058a124424983b907820f3c17c82fd03ce07a419581eb03de07cc19c81f9040208241088219069a089c1ad822f0e8a078416d81d90afe1d2431982df07d20f94188836906da1d343a8874b061e0d8c1b2836b06ba0dcc114835506260d3c18585910436) (ReplayFast.packedGroup 4 0xc6c11e83970abe0a1c1d2829505360a7c151875306ba08a41aa834f0616086c30f85150e9e084c2bd820b0dc2080c0cc834103460c140c086c48ea700040058009002a001c00980110aae155424a8497094e14742f985f1002e0794025830306120c34162849109260f0417c82fd03ce07a419581eb0e8a078416d81d90afe1d1c1e9874d04621d4c189837304760dac119831106be08ac1a8821d042a0834102875505fe1d0419781f5067607ec1a18203060a082c27c86c50426060410d81a3069e06641ab875106151d56000800500960ee41dd874503be1d1c1df83cb07f218ea3a9c0110bce00640f2804b079e1d1416d81d90afe1d1c1e982c70e9a16443a7830b0ea60c3c2c285270e42052c0a88123024a1d2437947538002002c0048015000e004c00285570aaa125424b84a70a3a17c4025830306120c34248849307720eec17c82fd03ce07a419581eb0e8a077c3a383bf06ce0d941af836d06ae0c441a7821b0426082c10181fb067607d419782ff07960fe431d474f8002002c0048015001e004424a84970bce17cc2f881e50e8a0b6c0ec857f0e9a187c394814b036605440e2811903721d4435f474d8002002c0048015000e004c002855b0aba155c2aa8495092e129c28e85f70bea17cc2f8804b06060c24186831d0642))) (q (ReplayFast.packedGroup 3 0xf0417c82fd03ce07a419581eb03de07cc19c81f9040208241088219069a1d140f082db0bc607642bf874d04520d541a7830b0436187c28a874f042615ec10586e1040606641a081a3060a060427586c48e9700040058009002a001c00980110ab2156c2ae85570aaa125424b84a70a3a17dc2fa85f30be2005c0f2804b06060c24186831d06420124162849109260f0416182f905fa0a740f3829703d20e9c195828903d60e640f7827b03e609cc19c826b03f20804104821104320d343a281e105b6178c0ec857f0e9a0974133826f04ee0e5414283a305260a643a5831907120e1c12a8269049a09c41c8824504f2) (q (ReplayFast.packedGroup 2 0x2c00380130022155c28e85e700320794025830d079e1d1416d81d90afe1d1c1e982c70e9a1d2c129824b048608ec3a7835d04620d9411c830f06e20c4c2c885850a4e1c840a58151024604943a486f28e9f00040058009002a001c00980110aaa125424b84a70be2005c0f2804b06060c2416284910926) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_38 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_38).2 = 0x2002000000001000000000001201008110010082000000010400800041020240 := by rfl
theorem last_38 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2002000000001000000000001201008110010082000000010400800041020240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_38 ok_38
set_option maxRecDepth 65536 in
private def pr_39 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xd0419d8305066613ac27c84d106021b0c25181a90d6a07140da475d8012005400380130ab615742fb85f5007a0c7419082ed0eaa0954126824306e6092c189825308fe0e1c3468269056e09c414f827905360e5c14a83a5050d1d6e000800b001200540078007002600442ad855d0aae15542b18495092e129c28e849b0afa18542fb85f50be617c40f2803700960c0c184830d063a0c84248849305f20bf40f381e9065607ac0f781f3067207e4100820904221d140f082db03b213343aa8255049a091411e86b3026e05a40c881c70e8e05440bd81a303ae0b9c08b8119025a05640af816302ca05fc0e886bf0e36128c2f5855f0eb61d7429585410d6a13f427c8759061e0d941b3823b06be090c1ab824b069e094c1c08347070e0c5c18382690902121c23e82710d5209e41608397053e0a1c14d829507491d66000800b0012005400380130aae155424a8497094e147430a85f1007a012c1818309061a0bb4248849305f20bf40f381e9065607ac0f781f306721d5412a824d048a0f4418283410406082c109821b06920d3c183835708fa12141af823304760db4121831104960f9c1c0831709021a34354807f011201a23aec0010016002400a8007002600442ac85570aaa125424b84a70a3a179c2f985f1007a00fc006804b06060c2418682ed0922124c1e682f905fa079c0f4832b03d607bc0f983390e8a07842f187110dc61cf438e862305de1d74121823b04660d941af875906ae0d041a782030436084c105475d8012005400380130ab615742fb85f5063a0c8402482c3053a1d140ef875504aa092c1bc8253062a0e1c134827104f20e5c14383a5052a0eb414d8323053e117c24482bd0d451d6e00380130022156424d857d0bce07943a282db03b213342c687210e3a15dc29a86aa8eb300040058007002600442ac851d0bce003402583cd061e1b8c1e8871d0b160c123abc0010016002400a8007002600442ac855b0aba155c2aa8495092e129c28e849b0afa179c2fb85f50be617c40f28037007a012c1818309061a0c74190804905da124424983bb079a0be417e81e703d20cac0f581ef03e60ce43a281df03c20b6c2f181d9099a0edc1da829b055a0acc14a83ab074a0a1c1cb827904e20e3c134831b070e17ac2af825306fe092c1bb824304760dac119836506220d7c1ab834f0436084c105820303f60d0419d83330602128c3a986b302d21d1c0bd82e702be05943ab83150e2219d439e845f0c460c8a3abc00100960f3429d85410b4a0c3c18b832308360f9c22d86568ea7004424d857d00961d140f08581061e0f4418284f90b161b140b681a902f607140ac815f02c605940da874d0a561ad23a5c0010016002400a800f092a125c24d85f30be200f4176874503c214543a58751028205bc0cc815102f6068c08c815f02fe1afc38884a30a561ad23a4c0010016002400a80070026155c2aa8495092e129c28e849b0be617c401e804b06060c2418682ed0922124c17c82fd03ce07a419581eb0e8a078417f832f03ea1d2419d84a303f6080c105821304360d3c3a9835f06ae0c2c28a874b0ea205bc0cc817b0346057c0bf87110a561ad23a9c009002a001c009855b0aba17dc2fa831d06421d54119823b0486092c129825d04ce09bc3a9827705320e5414983a305091d560048015000e004c2ad855d0c2a17dc2fa85f3063a0c8402482c3053a0a5c1d38289073209ec139826b04be0e24134831904e216dc13c8327072e0edc143829b052a0e923a9c001001200540018007002600442ac855b0aba126c2be85e70c2a17dc2fa85f303ca00bc025831d064201241dc83cd0e8a0b6c0ec84cd04aa0e04126824506e608f41b6836706221d4c19383b7076a0a6c1578295074a0a1c1cb827904e20e3c134831b070e0c64232865d05be0f9c1f686b3061e0c4c0e3858d0b22075c0e887208ea700040058009002a000c008849b0afa079401d804b0922124c3a282db03b213342db863900a20224038807f0c7a1d4c240847f05d60c5c18985310b06164437b86b3024a054409b47538022126c2be81e5005e00dc01e82ed0e8a0b6c0ec84cd0d121a2c16f82e70e8e1aca3a8c0010016002400a8007002600442b184a70a3a179c2fb85f50e8a07842f1861f0e9605040b7815102f604b40b2871b0bd61cf23a7c0010016001c00985570a3a079401d830d0e8a0b6c0ec84cd090211fc175874f04660d7c1ab830b0a321d2c360814102a2046a3a7c011093615f40f2874505b60764266823b06da090c1b9831104960de418983ff07020c542c183170d6615043a3474d8002002c0048015000e004c00885590a3a179c2f98039007a003402582ed079a1d140f085e30dc61c7430b873d05d21c423a5c0110afa1d140f085e30c3e145436e47498002002c0048015001e001c00980110ab615742ab8555092a125c253851d0afa18542fb85f50be617c4025830306120c3418e832100921244249874503c2178c18086bf0e820cd408c85b7067a054419381fd02820edc102829b041a0a5410a83a5043a0a1c1a8839704f209c4134825f04aa0934122823d046a0d841ac830b0c3e143c28a86dc8e8f00040058009002a003c24a8497093617cc2f8874503be078409b819102a2068c08c817f0d7e129425186bd09ee1ada3a2c1dd03b5) (q (ReplayFast.packedGroup 5 0x125c253851d093617dc2fa85f30be21d140ef81e10b32166c2f5871b025a06240a881a30272064c35a84a30d7d1d26000800b00120054001800f000e004c2ac855b0aba155c2aa8495092e129c28e86150bee17d42f985f1005e012c1818309061a0c7419080490922124c16182f905fa0a740f3829703d20e9c195828903d60e640f7827b03e60ce40fc82010412084410c834d0e8a077c0f0875504aa0934122823d046a0d843a484a106321d2c185835506b20d741a88231047209041248251070a099c1378277072a0a141d1829305321d5c19384830eb60b7c2c185810ebe1d842cc85eb0eb20c6c11d8391048609a4125838704a51d86000800b0012005400380130022155c2aa8563092a125c253851d093615f42fb85f50be2079401b804b06060c24186849109260be417e81e703d20cac0f581ef03e60ce43a281df03c20b6c0ec876105ce1d7411d823306ca1d641af830f0a6613dc274835707a20d3c10d82130416080c1a08753060a1c6c26886c3025a054409d47618002002c0048015001e001c00980050022158c24a8497094e147424d857d0bee17d42f985f103ca1d1416d81d9099a1d1c35784b10ec21d8c25186bf0232064c0a881a30e9a062438d476389361d140ef81e10d7a13dc35b474d8286051c0a4814f0e991d86000800b0012005400380130ac6129c28e85f70bea04e40b5815102f604b40ac815f02c605943a6871a8ebf00040058009002a001c0098005002215642ad855d0aae147424d857d0bee17d42f881e5006e0c24186831d06420124161829d052e0e9c144839904f61d140f082db03b213343aa8255049a091411e85e90a561d6411d824306e61d74125831305ce094c23f8747070e1abc13484b104e20e4413c831b072e0a1c1d28295075a0a6c14f82c10ebe0d3c1ab835f06ce0c3c22883230c4616842d786bb0e6607240eb81d28ebf00040058009002a001c0098555092a125c253849b0c2a012c181849109260be417e81e703d20cac0f581ef03e60ce40fc8201041208443a281e104360d1c109820b040607ec19d83330602128c35b813902d605440bd81170236047c090812b02ae1d7c2d084fd06460c1c244847d0d511d7e000800b001200540088497094e126c30a85f70be617c401181e5007a0bb43a281df03c20b6c2f181d9099a1b4427686cf05a2143427986d50d821aac2cf87188eb300040058009002a001c00980110aae155424a8497094e147424d857d0be20794025830306120c34248849305f20bf40f381e9065607ac0f781f306721d140f082db03b208cc1b2835f061e0d5c1e8834f0436084c105820303f6) (ReplayFast.packedGroup 4 0x2c00480150006001c00980110ab615742ab8555092a125c253851d093615f42f985f103ca00dc01c803d00960c0c184830d05da124424982f905fa079c0f4832b03d607bc0f9833903f20804104821104320d343a281e105b60764266875504aa0934122823d046a0d843a482e908d21d4418c830b06aa0d641ae83510462087411c821504820834102874b0eae157c3ad852b0ebe1d641b6831107f20fec17f86390e820cbc028810b094607d40448115067601c403f811303f60d0c31e86a50406082c109821b069e0d5c3a7835f0d0e0d9c17387530e8e1aca3afc011093615f40f2874505b6076426685810a761d1c359475b8002002c0048015000e004c2ab8555092a125c253851d0be2012c1818309061a124424982f905fa079c0f4832b03d61d5412a875b04660d7c1ab834f0436084c105820303f60cec0fa832f05fe0ff41fc831506220de4121836a8eb71d5412a824d048a08ec1b6824306220de41ff83148eaf00040058009002a001c00980110ab2156c2ae8563094e147424d857d0bee17d40f2831d06420124161829d052e0e9c144839904f61d140f082db03b2133418d871b072204b41348151070e04dc12986b304960ddc2c0824304760dac3ac83110a560ffc18a474b8002002c0048015001e001c0098563092a))) (q (ReplayFast.packedGroup 2 0xcac0f581ef0e8a077c3aa8255049a091411e823506c21d24166850f094a0c2c180835906660d4419d821d03f60854101820d0416081410981fd04360cf41a7833506ae0cbc1af82ff046612841e5823b06da0c64121831104960fe4129863b070e0a8c134829f04e20a6c13c8295072e0e9414347498002) (q (ReplayFast.packedGroup 1 0xc0078007002600142ad855d0aae155424a8497094e14742fb85f50be617c400f804b06060c24186831d0642124424983b907760be417e81e703d2) (ReplayFast.packedGroup 0 0x40058009002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_39 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_39).2 = 0x2002000000001000000000001202008110010082000000010400800041010240 := by rfl
theorem last_39 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2002000000001000000000001202008110010082000000010400800041010240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_39 ok_39
set_option maxRecDepth 65536 in
private def pr_40 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b0591)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_40 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_40).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_40 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_40 ok_40
set_option maxRecDepth 65536 in
private def pr_41 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x4305e5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_41 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_41).2 = 0x2000000000000000000000000000000020000000000000000000000000000 := by rfl
theorem last_41 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_41 ok_41
set_option maxRecDepth 65536 in
private def pr_42 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x485ef0029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_42 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_42).2 = 0x2000000000000000000000000000000020000000000000000000000000000000 := by rfl
theorem last_42 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_42 ok_42
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  by_cases h_126 : (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1)
  ·
    have b126 : plus l z d 126 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 61 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_126)
    by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
    ·
      have b62 : plus l z d 62 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_62)
      exact peel_all [125,253] _ (Reuse27.last_42 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b62,b126]) rfl
    ·
      have b62 : plus l z d 62 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
      by_cases h_120 : (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1)
      ·
        have b120 : plus l z d 120 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 55 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_120)
        by_cases h_56 : (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1)
        ·
          have b56 : plus l z d 56 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 55 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_56)
          exact peel_all [113,241] _ (Reuse27.last_41 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b56,b120]) rfl
        ·
          have b56 : plus l z d 56 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 55 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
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
              exact peel_all [17,145] _ (Reuse27.last_40 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [6,9,16,24,30,47,58,64,97,103,112,124,128,135,145,153,156,204,241,253] _ (Reuse27.last_39 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b12,b15,b23,b29,b32,b48,b51,b56,b62,b64,b67,b72,b76,b78,b102,b120,b126]) rfl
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
              exact peel_all [6,9,17,24,30,47,58,64,97,103,112,124,128,135,144,153,156,204,241,253] _ (Reuse27.last_38 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b12,b15,b23,b29,b32,b48,b51,b56,b62,b64,b67,b72,b76,b78,b102,b120,b126]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [6,9,16,24,30,47,58,64,97,103,112,124,128,135,144,153,156,204,241,253] _ (Reuse27.last_37 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b12,b15,b23,b29,b32,b48,b51,b56,b62,b64,b67,b72,b76,b78,b102,b120,b126]) rfl
      ·
        have b120 : plus l z d 120 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 55 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_120) (eq.mp a))
        by_cases h_56 : (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1)
        ·
          have b56 : plus l z d 56 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 55 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_56)
          by_cases h_71 : (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1)
          ·
            have b71 : plus l z d 71 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 71 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 6 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_71)
            by_cases h_7 : (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1)
            ·
              have b7 : plus l z d 7 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_7)
              exact peel_all [15,143] _ (Reuse27.last_36 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b7,b71]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [9,47,103,135,143,156,204,253] _ (Reuse27.last_35 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b23,b51,b67,b71,b78,b102,b126]) rfl
          ·
            have b71 : plus l z d 71 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 71 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 6 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_71) (eq.mp a))
            by_cases h_7 : (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1)
            ·
              have b7 : plus l z d 7 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_7)
              exact peel_all [6,9,15,24,30,47,58,64,97,103,113,124,128,135,142,153,156,204,240,253] _ (Reuse27.last_34 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b7,b12,b15,b23,b29,b32,b48,b51,b56,b62,b64,b67,b71,b76,b78,b102,b120,b126]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [6,9,14,24,30,47,58,64,97,103,113,124,128,135,142,153,156,204,240,253] _ (Reuse27.last_33 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b7,b12,b15,b23,b29,b32,b48,b51,b56,b62,b64,b67,b71,b76,b78,b102,b120,b126]) rfl
        ·
          have b56 : plus l z d 56 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 55 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
          by_cases h_70 : (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1)
          ·
            have b70 : plus l z d 70 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 5 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_70)
            by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
            ·
              have b6 : plus l z d 6 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_6)
              exact peel_all [13,141] _ (Reuse27.last_32 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b6,b70]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              exact peel_all [6,9,12,24,30,47,58,64,97,103,112,124,128,135,141,153,156,204,240,253] _ (Reuse27.last_31 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b6,b12,b15,b23,b29,b32,b48,b51,b56,b62,b64,b67,b70,b76,b78,b102,b120,b126]) rfl
          ·
            have b70 : plus l z d 70 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 5 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_70) (eq.mp a))
            by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
            ·
              have b6 : plus l z d 6 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_6)
              exact peel_all [9,13,135] _ (Reuse27.last_30 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b4,b6,b67]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              exact peel_all [6,9,12,24,30,47,58,64,97,103,112,128,135,140,153,156,204,240,253] _ (Reuse27.last_29 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b6,b12,b15,b23,b29,b32,b48,b51,b56,b64,b67,b70,b76,b78,b102,b120,b126]) rfl
  ·
    have b126 : plus l z d 126 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 61 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_126) (eq.mp a))
    by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
    ·
      have b62 : plus l z d 62 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_62)
      by_cases h_104 : (∃ i,(z i).2.val=39 ∧ (z i).1≠(z 0).1)
      ·
        have b104 : plus l z d 104 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 104 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 39 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_104)
        by_cases h_40 : (∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1)
        ·
          have b40 : plus l z d 40 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 40 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 39 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_40)
          exact peel_all [81,209] _ (Reuse27.last_28 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b40,b104]) rfl
        ·
          have b40 : plus l z d 40 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 40 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 39 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_40) (eq.mp a))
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
              exact peel_all [9,21,135] _ (Reuse27.last_27 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b4,b10,b67]) rfl
            ·
              have b10 : plus l z d 10 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 10 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 9 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_10) (eq.mp a))
              exact peel_all [9,20,24,30,47,58,64,80,97,103,125,128,135,149,153,156,204,209,252] _ (Reuse27.last_26 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b10,b12,b15,b23,b29,b32,b40,b48,b51,b62,b64,b67,b74,b76,b78,b102,b104,b126]) rfl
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
              exact peel_all [9,21,135] _ (Reuse27.last_25 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b4,b10,b67]) rfl
            ·
              have b10 : plus l z d 10 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 10 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 9 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_10) (eq.mp a))
              exact peel_all [6,9,20,24,30,47,58,64,80,97,103,125,128,135,148,153,156,204,209,252] _ (Reuse27.last_24 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b10,b12,b15,b23,b29,b32,b40,b48,b51,b62,b64,b67,b74,b76,b78,b102,b104,b126]) rfl
      ·
        have b104 : plus l z d 104 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 104 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 39 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_104) (eq.mp a))
        by_cases h_40 : (∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1)
        ·
          have b40 : plus l z d 40 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 40 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 39 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_40)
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
              exact peel_all [17,145] _ (Reuse27.last_23 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [6,9,16,24,30,47,58,64,81,97,103,125,128,135,145,153,156,204,208,252] _ (Reuse27.last_22 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b12,b15,b23,b29,b32,b40,b48,b51,b62,b64,b67,b72,b76,b78,b102,b104,b126]) rfl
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
              exact peel_all [6,9,17,30,58,64,81,97,103,125,135,153,156,204,208] _ (Reuse27.last_21 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b15,b29,b32,b40,b48,b51,b62,b67,b76,b78,b102,b104]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [6,9,16,24,30,47,58,64,81,97,103,125,128,135,144,153,156,204,208,252] _ (Reuse27.last_20 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b12,b15,b23,b29,b32,b40,b48,b51,b62,b64,b67,b72,b76,b78,b102,b104,b126]) rfl
        ·
          have b40 : plus l z d 40 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 40 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 39 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_40) (eq.mp a))
          exact peel_all [6,9,24,30,47,58,64,80,97,103,125,128,135,153,156,204,208,252] _ (Reuse27.last_19 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b15,b23,b29,b32,b40,b48,b51,b62,b64,b67,b76,b78,b102,b104,b126]) rfl
    ·
      have b62 : plus l z d 62 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
      by_cases h_108 : (∃ i,(z i).2.val=43 ∧ (z i).1≠(z 0).1)
      ·
        have b108 : plus l z d 108 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 108 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 43 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_108)
        by_cases h_44 : (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1)
        ·
          have b44 : plus l z d 44 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 44 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 43 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_44)
          exact peel_all [89,217] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b44,b108]) rfl
        ·
          have b44 : plus l z d 44 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 44 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 43 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_44) (eq.mp a))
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
              exact peel_all [85,213] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b42,b106]) rfl
            ·
              have b42 : plus l z d 42 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 42 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 41 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_42) (eq.mp a))
              exact peel_all [6,9,24,30,47,58,64,84,88,97,103,124,128,135,153,156,204,213,217,252] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b15,b23,b29,b32,b42,b44,b48,b51,b62,b64,b67,b76,b78,b102,b106,b108,b126]) rfl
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
              exact peel_all [6,9,24,30,47,58,64,85,88,97,103,124,128,135,153,156,204,212,217,252] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b15,b23,b29,b32,b42,b44,b48,b51,b62,b64,b67,b76,b78,b102,b106,b108,b126]) rfl
            ·
              have b42 : plus l z d 42 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 42 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 41 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_42) (eq.mp a))
              exact peel_all [6,9,24,30,47,58,64,84,88,97,103,124,128,135,153,156,204,212,217,252] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b15,b23,b29,b32,b42,b44,b48,b51,b62,b64,b67,b76,b78,b102,b106,b108,b126]) rfl
      ·
        have b108 : plus l z d 108 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 108 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 43 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_108) (eq.mp a))
        by_cases h_44 : (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1)
        ·
          have b44 : plus l z d 44 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 44 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 43 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_44)
          by_cases h_109 : (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1)
          ·
            have b109 : plus l z d 109 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 109 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 44 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_109)
            by_cases h_45 : (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1)
            ·
              have b45 : plus l z d 45 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 44 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_45)
              exact peel_all [91,219] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b45,b109]) rfl
            ·
              have b45 : plus l z d 45 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 44 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
              exact peel_all [9,24,30,47,58,64,89,90,97,103,124,128,135,153,156,204,216,219,252] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b15,b23,b29,b32,b44,b45,b48,b51,b62,b64,b67,b76,b78,b102,b108,b109,b126]) rfl
          ·
            have b109 : plus l z d 109 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 109 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 44 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_109) (eq.mp a))
            by_cases h_45 : (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1)
            ·
              have b45 : plus l z d 45 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 44 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_45)
              exact peel_all [9,24,30,58,64,89,91,97,103,124,135,153,156,204,216,218,252] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b15,b29,b32,b44,b45,b48,b51,b62,b67,b76,b78,b102,b108,b109,b126]) rfl
            ·
              have b45 : plus l z d 45 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 44 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
              exact peel_all [6,9,24,30,47,58,64,89,90,97,103,124,128,135,153,156,204,216,218,252] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b15,b23,b29,b32,b44,b45,b48,b51,b62,b64,b67,b76,b78,b102,b108,b109,b126]) rfl
        ·
          have b44 : plus l z d 44 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 44 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 43 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_44) (eq.mp a))
          by_cases h_107 : (∃ i,(z i).2.val=42 ∧ (z i).1≠(z 0).1)
          ·
            have b107 : plus l z d 107 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 107 = true ↔ (∃ i,(z i).2.val=42 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 42 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_107)
            by_cases h_43 : (∃ i,(z i).2.val=42 ∧ (z i).1=(z 0).1)
            ·
              have b43 : plus l z d 43 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 43 = true ↔ (∃ i,(z i).2.val=42 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 42 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_43)
              exact peel_all [87,215] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b43,b107]) rfl
            ·
              have b43 : plus l z d 43 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 43 = true ↔ (∃ i,(z i).2.val=42 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 42 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_43) (eq.mp a))
              by_cases h_65 : (∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1)
              ·
                have b65 : plus l z d 65 = true := by
                  rw [plus,if_pos (by decide)]
                  have eq : total l z d 65 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1) := by
                    rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                    change assign z (slot 0 1) = true ↔ _
                    rw [cell (p:=z) (by decide) (by decide)]
                    simp [Seen,col,layer,pack]
                  exact eq.mpr (h_65)
                by_cases h_1 : (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1)
                ·
                  have b1 : plus l z d 1 = true := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 0 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact eq.mpr (h_1)
                  exact peel_all [3,6,9,24,30,47,58,64,86,88,97,103,124,128,131,135,153,156,204,215,216,252] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b15,b23,b29,b32,b43,b44,b48,b51,b62,b64,b65,b67,b76,b78,b102,b107,b108,b126]) rfl
                ·
                  have b1 : plus l z d 1 = false := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 0 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact Bool.eq_false_iff.mpr (fun a => (h_1) (eq.mp a))
                  exact peel_all [2] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b1]) rfl
              ·
                have b65 : plus l z d 65 = false := by
                  rw [plus,if_pos (by decide)]
                  have eq : total l z d 65 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1) := by
                    rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                    change assign z (slot 0 1) = true ↔ _
                    rw [cell (p:=z) (by decide) (by decide)]
                    simp [Seen,col,layer,pack]
                  exact Bool.eq_false_iff.mpr (fun a => (h_65) (eq.mp a))
                by_cases h_1 : (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1)
                ·
                  have b1 : plus l z d 1 = true := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 0 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact eq.mpr (h_1)
                  exact peel_all [130] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b65]) rfl
                ·
                  have b1 : plus l z d 1 = false := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 0 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact Bool.eq_false_iff.mpr (fun a => (h_1) (eq.mp a))
                  exact peel_all [2] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b1]) rfl
          ·
            have b107 : plus l z d 107 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 107 = true ↔ (∃ i,(z i).2.val=42 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 42 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_107) (eq.mp a))
            by_cases h_43 : (∃ i,(z i).2.val=42 ∧ (z i).1=(z 0).1)
            ·
              have b43 : plus l z d 43 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 43 = true ↔ (∃ i,(z i).2.val=42 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 42 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_43)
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
                  exact peel_all [17,145] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
                ·
                  have b8 : plus l z d 8 = false := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 7 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
                  exact peel_all [6,9,16,24,30,47,58,64,87,88,97,103,124,128,135,145,153,156,204,214,216,252] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b12,b15,b23,b29,b32,b43,b44,b48,b51,b62,b64,b67,b72,b76,b78,b102,b107,b108,b126]) rfl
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
                  exact peel_all [6,9,17,24,30,47,58,64,87,88,97,103,124,128,135,144,153,156,204,214,216,252] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b12,b15,b23,b29,b32,b43,b44,b48,b51,b62,b64,b67,b72,b76,b78,b102,b107,b108,b126]) rfl
                ·
                  have b8 : plus l z d 8 = false := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 7 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
                  exact peel_all [6,9,16,24,30,47,58,64,87,88,97,103,124,128,135,144,153,156,204,216,252] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b12,b15,b23,b29,b32,b43,b44,b48,b51,b62,b64,b67,b72,b76,b78,b102,b108,b126]) rfl
            ·
              have b43 : plus l z d 43 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 43 = true ↔ (∃ i,(z i).2.val=42 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 42 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_43) (eq.mp a))
              exact peel_all [9,24,30,47,58,64,86,88,97,103,124,128,135,153,156,204,214,216,252] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b15,b23,b29,b32,b43,b44,b48,b51,b62,b64,b67,b76,b78,b102,b107,b108,b126]) rfl
