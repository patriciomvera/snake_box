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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (leaf 4588025)) (.fork (leaf 4211067) (.fork (leaf 4522433) (leaf 46734412128261)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 138003676356763))) (.fork (leaf 83022725570691) (.fork (leaf 121506572230805) (leaf 16084282273381965851))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 56628540203047)))) (.fork (.fork (leaf 57842559) (.fork (leaf 141304224768221) (leaf 4506053))) (.fork (leaf 62129454243881) (.fork (leaf 42548682827) (leaf 4309325))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)) (.fork (leaf 97318524526761) (.fork (leaf 1267728283010415679234809266304) (leaf 136903762043033)))) (.fork (.fork (leaf 107211444477955) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 4588023))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (leaf 121510599237829) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 41206341687) (.fork (leaf 4292977) (leaf 57236277))) (.fork (leaf 141304358904001) (.fork (leaf 59930162339885) (leaf 141303956250857))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)) (.fork (leaf 103915996946589) (.fork (leaf 124806583574659) (leaf 475457037097)))) (.fork (.fork (leaf 4588029) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 138005018599635))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106113677893777) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311)))) (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 1247920940039696207939779362936))) (.fork (leaf 58384713) (.fork (leaf 139105066770555) (leaf 452503003883))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 35 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69825498701911) (leaf 601)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 119310502125765)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 673) (leaf 140204444672183))) (.fork (leaf 4506029) (.fork (leaf 455724622579) (leaf 42817151055))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 136903762026649)))) (.fork (.fork (leaf 107213323526147) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (leaf 54696447) (.fork (leaf 4260137) (leaf 58384681))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 11 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489723) (leaf 4325757)) (.fork (leaf 51809779796) (.fork (leaf 56630687899719) (leaf 4588005)))) (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 1178595087991454503742496931932))) (.fork (leaf 110511187370119) (.fork (leaf 822053845287203943693542834244) (leaf 57285435))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 7 (by decide)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224686273) (.fork (leaf 4456857) (leaf 56367819))) (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 62127843418129)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 476933612333) (leaf 128108608430249))) (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 4407775))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 4440523) (.fork (leaf 48453926946) (leaf 55530505183301)))) (.fork (.fork (leaf 129207851573347) (.fork (leaf 450892194535) (leaf 4342099))) (.fork (leaf 4424185) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))))) :=
  ⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (leaf 4538769) (.fork (leaf 138003407790235) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 57056031) (.fork (leaf 1163737993836125587323841855574) (leaf 15940131898786537499))) (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 4440533))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587973) (leaf 66527500754985)) (.fork (leaf 55614063) (.fork (leaf 31339772813353) (leaf 53565813)))) (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (leaf 123709622493337) (.fork (leaf 16480603444543774819) (leaf 120407060602907))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩⟩,⟨⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (leaf 4276601) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 51407077454) (leaf 47834058006599))) (.fork (leaf 453979579121) (.fork (leaf 92918464454791) (leaf 62125695672361))))) :=
  ⟨⟨⟨(monoC true 21 8 (by decide)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 15 31 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4210971) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806)))) (.fork (.fork (leaf 444985893593) (.fork (leaf 100617059377319) (leaf 58203051))) (.fork (leaf 457201197817) (.fork (leaf 647) (leaf 55528894341157))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩,⟨(incC true 17 35 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313))) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 140203907735727) (leaf 464852542219)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 140204578660475))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95115071037453) (leaf 50601672770)) (.fork (leaf 99516339658901) (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 45636067449) (leaf 69823216672815))) (.fork (leaf 443643552467) (.fork (leaf 58022805) (leaf 4235779)))) (.fork (.fork (leaf 96214716899371) (.fork (leaf 53823291506) (leaf 641))) (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 5 (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 4522497)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 4432411) (leaf 16228415060087103611))) (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 137997098901619))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨(incC true 22 44 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52212482138) (.fork (leaf 135801968418967) (leaf 631))) (.fork (leaf 437334549187) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 76425118900227) (leaf 16516663028424859803))) (.fork (leaf 138004481728715) (.fork (leaf 4538777) (leaf 124801482776611))))) :=
  ⟨⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(incC true 4 8 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 96218744217647) (.fork (leaf 53332287348809) (leaf 140204578824383)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136901614297269) (leaf 655))) (.fork (leaf 473577759523) (.fork (leaf 101716972740661) (leaf 88521223397517))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(incC true 28 56 8 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 4424105) (.fork (leaf 58384761) (leaf 140204713140347))) (.fork (leaf 4587985) (.fork (leaf 4555201) (leaf 55530505150469))))) :=
  ⟨⟨⟨(monoC true 23 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473315) (leaf 4506001)) (.fork (leaf 121506572230797) (.fork (leaf 105015105871919) (leaf 4432411)))) (.fork (.fork (leaf 16079778123998781467) (.fork (leaf 458812007165) (leaf 101716973658265))) (.fork (leaf 665) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (leaf 635) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 57449295) (.fork (leaf 106114751783085) (leaf 1267728283084202655529647472768))) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 69826572574767) (leaf 56531679))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 26 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 55401045)))) (.fork (.fork (leaf 4522421) (.fork (leaf 615) (leaf 4571527))) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 68726792233005) (leaf 16516627844052246619))))) :=
  ⟨⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (leaf 5014110) (.fork (leaf 141302345474257) (leaf 54303183)))) (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (leaf 58186665) (.fork (leaf 141304358985975) (leaf 54494462076))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 29140078370853) (.fork (leaf 66528440279095) (leaf 138005018599603)))) (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 4407731))) (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))))) :=
  ⟨⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 132505178546321)))) (.fork (.fork (leaf 137997233119347) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 55253571))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 56171187)))) (.fork (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 58006419))) (.fork (leaf 4440573) (.fork (leaf 1084509830362490931464203714614) (leaf 639))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (leaf 16480616639220310139) (.fork (leaf 45631544647683) (leaf 46843117578)))) (.fork (.fork (leaf 58384685) (.fork (leaf 4522491) (leaf 4358525))) (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 629))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 21 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 110512261111943) (leaf 67627683438675))) (.fork (leaf 822024830477183337389646970892) (.fork (leaf 16228362279233740827) (leaf 138004616012003)))) (.fork (.fork (leaf 4473241) (.fork (leaf 461765157637) (leaf 140200686117039))) (.fork (leaf 124802288115811) (.fork (leaf 445254361817) (leaf 931005867666333555936184696888))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),⟨(incC true 9 19 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 4407799) (leaf 58383297))) (.fork (leaf 105015105904687) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 111610833232003))) (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)))) (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 1148876064014398190837610709072))) (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 452368769771)))) (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 53332287332425) (leaf 15935627749403353115))) (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 1143928535577245169356555534414)) (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 57731273269289)))) (.fork (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 53582199))) (.fork (leaf 4456945) (.fork (leaf 106113677910169) (leaf 470758843163))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 136903762026697) (leaf 69826438291503))) (.fork (leaf 16476099295160590435) (.fork (leaf 125909315919971) (leaf 54680061)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 4301323) (leaf 4407803))) (.fork (leaf 4268551) (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 435857973953) (.fork (leaf 57269049) (leaf 141304224751809)))) (.fork (.fork (leaf 4243739) (.fork (leaf 114912455598217) (leaf 812149115899509319876720771140))) (.fork (leaf 123709622067353) (.fork (leaf 56351433) (leaf 54335955))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(incC true 3 7 2 (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(monoC true 9 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 472369652513)))) (.fork (.fork (leaf 38655893521) (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232))) (.fork (leaf 48185458718) (.fork (leaf 54431396159491) (leaf 990414902064898750246649135120))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053)))) (.fork (.fork (leaf 452771472107) (.fork (leaf 53002939) (leaf 4227441))) (.fork (leaf 467805692693) (.fork (leaf 66526963769417) (leaf 141304358969537))))) :=
  ⟨⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),⟨(incC true 2 4 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (leaf 15935667331822084195) (.fork (leaf 1010224360840251973481186525208) (leaf 681)))) (.fork (.fork (leaf 475322802985) (.fork (leaf 4522493) (leaf 4235779))) (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53746059) (leaf 138005152948451)) (.fork (leaf 106113677893785) (.fork (leaf 40133315338245) (leaf 68725987057741)))) (.fork (.fork (leaf 4555265) (.fork (leaf 99513654485043) (leaf 136903761928345))) (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920))))) :=
  ⟨⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (leaf 141304224768245) (.fork (leaf 4440517) (leaf 66528037642343)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 42414448713) (leaf 66528306044981))) (.fork (leaf 80823165411331) (.fork (leaf 16512158879041675419) (leaf 138004481728683))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (leaf 131403384971311) (.fork (leaf 136904835899593) (leaf 55990941))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 44025258081) (leaf 442032743119))) (.fork (leaf 4440565) (.fork (leaf 57826173) (leaf 134702322065461)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 121506840682651) (leaf 4456897))) (.fork (leaf 4243813) (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 470624609051)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))) (.fork (leaf 102814874558491) (.fork (leaf 463107498759) (leaf 4260217))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 51272843340))) (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 84122371432583)))) (.fork (.fork (leaf 53188935) (.fork (leaf 4334095) (leaf 822053845287203942044074016780))) (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 4587991))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 3 1 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 25 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120406925860891) (leaf 119311039013061)) (.fork (leaf 16512123694669062235) (.fork (leaf 56335047) (leaf 124801751228515)))) (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 125906229502117) (leaf 476665144109))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 43354087511))) (.fork (leaf 1183547452611514839356069363806) (.fork (leaf 29140078338053) (leaf 139104933028021)))) (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 99513654517813))) (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 137997233119339))))) :=
  ⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 4243797)) (.fork (leaf 140204578791547) (.fork (leaf 50467438656) (leaf 452637237995)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 4407687) (leaf 911196409186092210184164016176))) (.fork (leaf 467671458581) (.fork (leaf 131404458745903) (leaf 141304358969585))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 26941189365801) (.fork (leaf 136905775325399) (leaf 62129722662957))) (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 4465183) (leaf 53689057392))) (.fork (leaf 455858856691) (.fork (leaf 42951385169) (leaf 132504104607917))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16476112489837125755) (leaf 4309323)) (.fork (leaf 56695539) (.fork (leaf 127008962797667) (leaf 54712833)))) (.fork (.fork (leaf 4309289) (.fork (leaf 137997233135739) (leaf 141303956283609))) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 42280214599) (leaf 4440541))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (leaf 124801482776643) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 132506789388489))) (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95118293082253) (leaf 441898509007)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 88521223397525)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 451026428647) (leaf 4473337))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 58384753) (leaf 841863304062557166928214507588))) (.fork (leaf 139105067032699) (.fork (leaf 4358523) (leaf 124807791796355)))) (.fork (.fork (leaf 50064736314) (.fork (leaf 55237185) (leaf 40266702889))) (.fork (leaf 109411541508227) (.fork (leaf 911196409186092210183895384112) (leaf 4440477))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),⟨(endC h 55 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(monoC true 14 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 66526963769429) (.fork (leaf 114912455614661) (leaf 136904835670185)))) (.fork (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 443375084243))) (.fork (leaf 57990033) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))))) :=
  ⟨⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 6 (by decide)),⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨(monoC true 29 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))) (.fork (leaf 5218508) (.fork (leaf 66524279136309) (leaf 4489713)))) (.fork (.fork (leaf 97318390276241) (.fork (leaf 67626072694811) (leaf 1267728283084220674327277469824))) (.fork (leaf 119311307448473) (.fork (leaf 127008827564131) (leaf 4227369))))) :=
  ⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4325753) (leaf 4440571)) (.fork (leaf 121510330671253) (.fork (leaf 4555237) (leaf 454113813233)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 767577834835439091427274276902) (leaf 92919001325703))) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 461630923525) (leaf 445120127705))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),⟨(incC true 20 41 7 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (leaf 136904835915945) (.fork (leaf 457335431929) (leaf 4571575)))) (.fork (.fork (leaf 649) (.fork (leaf 30239724216359) (leaf 139104664461493))) (.fork (leaf 123708011454617) (.fork (leaf 577) (leaf 4563499))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 4325715))) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 58384737) (leaf 4342101))))) :=
  ⟨⟨⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 47 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (leaf 65427854876743) (.fork (leaf 117110136348821) (leaf 4440501)))) (.fork (.fork (leaf 4260209) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (leaf 106115557138605) (.fork (leaf 4366867) (leaf 141302345474265))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58039191) (leaf 66528037642313)) (.fork (leaf 119311441272983) (.fork (leaf 643) (leaf 53762445)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (leaf 464584073995) (.fork (leaf 47380054034) (leaf 125909316690019))))) :=
  ⟨⟨⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54843921) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (leaf 62129454243913) (.fork (leaf 118207768879239) (leaf 633)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 99517815234611))))) :=
  ⟨⟨⟨(monoC true 12 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 89619258433539) (.fork (leaf 62129856897071) (leaf 4309321))) (.fork (leaf 132507057823917) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (leaf 1105924) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (leaf 7129) (.fork (leaf 136904835899561) (leaf 458677773053))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(limitC h true),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 657) (leaf 473711993635))) (.fork (leaf 138003542139035) (.fork (leaf 86322065875085) (leaf 56924943)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4407779) (leaf 4456849))) (.fork (leaf 140204577906811) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4588025)) (.fork (leaf 4211067) (.fork (leaf 4522433) (leaf 46734412128261)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 138003676356763))) (.fork (leaf 83022725570691) (.fork (leaf 121506572230805) (leaf 16084282273381965851))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 56628540203047)))) (.fork (.fork (leaf 57842559) (.fork (leaf 141304224768221) (leaf 4506053))) (.fork (leaf 62129454243881) (.fork (leaf 42548682827) (leaf 4309325)))))) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)) (.fork (leaf 97318524526761) (.fork (leaf 1267728283010415679234809266304) (leaf 136903762043033)))) (.fork (.fork (leaf 107211444477955) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 4588023))))) (.fork (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (leaf 121510599237829) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 41206341687) (.fork (leaf 4292977) (leaf 57236277))) (.fork (leaf 141304358904001) (.fork (leaf 59930162339885) (leaf 141303956250857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)) (.fork (leaf 103915996946589) (.fork (leaf 124806583574659) (leaf 475457037097)))) (.fork (.fork (leaf 4588029) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 106113677893777) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311)))) (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 1247920940039696207939779362936))) (.fork (leaf 58384713) (.fork (leaf 139105066770555) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 601)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 119310502125765)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 673) (leaf 140204444672183))) (.fork (leaf 4506029) (.fork (leaf 455724622579) (leaf 42817151055))))) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 136903762026649)))) (.fork (.fork (leaf 107213323526147) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (leaf 54696447) (.fork (leaf 4260137) (leaf 58384681)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4325757)) (.fork (leaf 51809779796) (.fork (leaf 56630687899719) (leaf 4588005)))) (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 1178595087991454503742496931932))) (.fork (leaf 110511187370119) (.fork (leaf 822053845287203943693542834244) (leaf 57285435))))) (.fork (.fork (.fork (leaf 141304224686273) (.fork (leaf 4456857) (leaf 56367819))) (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 62127843418129)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 476933612333) (leaf 128108608430249))) (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 4440523) (.fork (leaf 48453926946) (leaf 55530505183301)))) (.fork (.fork (leaf 129207851573347) (.fork (leaf 450892194535) (leaf 4342099))) (.fork (leaf 4424185) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))))) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (leaf 4538769) (.fork (leaf 138003407790235) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 57056031) (.fork (leaf 1163737993836125587323841855574) (leaf 15940131898786537499))) (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 4440533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 66527500754985)) (.fork (leaf 55614063) (.fork (leaf 31339772813353) (leaf 53565813)))) (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (leaf 123709622493337) (.fork (leaf 16480603444543774819) (leaf 120407060602907))))) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (leaf 4276601) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 51407077454) (leaf 47834058006599))) (.fork (leaf 453979579121) (.fork (leaf 92918464454791) (leaf 62125695672361)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806)))) (.fork (.fork (leaf 444985893593) (.fork (leaf 100617059377319) (leaf 58203051))) (.fork (leaf 457201197817) (.fork (leaf 647) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313))) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 140203907735727) (leaf 464852542219)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 140204578660475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 50601672770)) (.fork (leaf 99516339658901) (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))))) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 45636067449) (leaf 69823216672815))) (.fork (leaf 443643552467) (.fork (leaf 58022805) (leaf 4235779)))) (.fork (.fork (leaf 96214716899371) (.fork (leaf 53823291506) (leaf 641))) (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 4522497)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 4432411) (leaf 16228415060087103611))) (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 52212482138) (.fork (leaf 135801968418967) (leaf 631))) (.fork (leaf 437334549187) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 76425118900227) (leaf 16516663028424859803))) (.fork (leaf 138004481728715) (.fork (leaf 4538777) (leaf 124801482776611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 96218744217647) (.fork (leaf 53332287348809) (leaf 140204578824383)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136901614297269) (leaf 655))) (.fork (leaf 473577759523) (.fork (leaf 101716972740661) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 4424105) (.fork (leaf 58384761) (leaf 140204713140347))) (.fork (leaf 4587985) (.fork (leaf 4555201) (leaf 55530505150469)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506001)) (.fork (leaf 121506572230797) (.fork (leaf 105015105871919) (leaf 4432411)))) (.fork (.fork (leaf 16079778123998781467) (.fork (leaf 458812007165) (leaf 101716973658265))) (.fork (leaf 665) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (leaf 635) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 57449295) (.fork (leaf 106114751783085) (leaf 1267728283084202655529647472768))) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 69826572574767) (leaf 56531679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 55401045)))) (.fork (.fork (leaf 4522421) (.fork (leaf 615) (leaf 4571527))) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 68726792233005) (leaf 16516627844052246619))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (leaf 5014110) (.fork (leaf 141302345474257) (leaf 54303183)))) (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (leaf 58186665) (.fork (leaf 141304358985975) (leaf 54494462076)))))) (.fork (.fork (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 29140078370853) (.fork (leaf 66528440279095) (leaf 138005018599603)))) (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 4407731))) (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))))) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 132505178546321)))) (.fork (.fork (leaf 137997233119347) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 55253571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 56171187)))) (.fork (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 58006419))) (.fork (leaf 4440573) (.fork (leaf 1084509830362490931464203714614) (leaf 639))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (leaf 16480616639220310139) (.fork (leaf 45631544647683) (leaf 46843117578)))) (.fork (.fork (leaf 58384685) (.fork (leaf 4522491) (leaf 4358525))) (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 629)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 110512261111943) (leaf 67627683438675))) (.fork (leaf 822024830477183337389646970892) (.fork (leaf 16228362279233740827) (leaf 138004616012003)))) (.fork (.fork (leaf 4473241) (.fork (leaf 461765157637) (leaf 140200686117039))) (.fork (leaf 124802288115811) (.fork (leaf 445254361817) (leaf 931005867666333555936184696888))))) (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 4407799) (leaf 58383297))) (.fork (leaf 105015105904687) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 111610833232003))) (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)))) (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 1148876064014398190837610709072))) (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 452368769771)))) (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 53332287332425) (leaf 15935627749403353115))) (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 1143928535577245169356555534414)) (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 57731273269289)))) (.fork (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 53582199))) (.fork (leaf 4456945) (.fork (leaf 106113677910169) (leaf 470758843163))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 136903762026697) (leaf 69826438291503))) (.fork (leaf 16476099295160590435) (.fork (leaf 125909315919971) (leaf 54680061)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 4301323) (leaf 4407803))) (.fork (leaf 4268551) (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 435857973953) (.fork (leaf 57269049) (leaf 141304224751809)))) (.fork (.fork (leaf 4243739) (.fork (leaf 114912455598217) (leaf 812149115899509319876720771140))) (.fork (leaf 123709622067353) (.fork (leaf 56351433) (leaf 54335955))))) (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 472369652513)))) (.fork (.fork (leaf 38655893521) (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232))) (.fork (leaf 48185458718) (.fork (leaf 54431396159491) (leaf 990414902064898750246649135120)))))) (.fork (.fork (.fork (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053)))) (.fork (.fork (leaf 452771472107) (.fork (leaf 53002939) (leaf 4227441))) (.fork (leaf 467805692693) (.fork (leaf 66526963769417) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (leaf 15935667331822084195) (.fork (leaf 1010224360840251973481186525208) (leaf 681)))) (.fork (.fork (leaf 475322802985) (.fork (leaf 4522493) (leaf 4235779))) (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53746059) (leaf 138005152948451)) (.fork (leaf 106113677893785) (.fork (leaf 40133315338245) (leaf 68725987057741)))) (.fork (.fork (leaf 4555265) (.fork (leaf 99513654485043) (leaf 136903761928345))) (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920))))) (.fork (.fork (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (leaf 141304224768245) (.fork (leaf 4440517) (leaf 66528037642343)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 42414448713) (leaf 66528306044981))) (.fork (leaf 80823165411331) (.fork (leaf 16512158879041675419) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (leaf 131403384971311) (.fork (leaf 136904835899593) (leaf 55990941))))) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 44025258081) (leaf 442032743119))) (.fork (leaf 4440565) (.fork (leaf 57826173) (leaf 134702322065461)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 121506840682651) (leaf 4456897))) (.fork (leaf 4243813) (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 470624609051)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))) (.fork (leaf 102814874558491) (.fork (leaf 463107498759) (leaf 4260217))))) (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 51272843340))) (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 84122371432583)))) (.fork (.fork (leaf 53188935) (.fork (leaf 4334095) (leaf 822053845287203942044074016780))) (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 4587991)))))) (.fork (.fork (.fork (.fork (leaf 120406925860891) (leaf 119311039013061)) (.fork (leaf 16512123694669062235) (.fork (leaf 56335047) (leaf 124801751228515)))) (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 125906229502117) (leaf 476665144109))))) (.fork (.fork (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 43354087511))) (.fork (leaf 1183547452611514839356069363806) (.fork (leaf 29140078338053) (leaf 139104933028021)))) (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 99513654517813))) (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 137997233119339))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 4243797)) (.fork (leaf 140204578791547) (.fork (leaf 50467438656) (leaf 452637237995)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 4407687) (leaf 911196409186092210184164016176))) (.fork (leaf 467671458581) (.fork (leaf 131404458745903) (leaf 141304358969585))))) (.fork (.fork (.fork (leaf 26941189365801) (.fork (leaf 136905775325399) (leaf 62129722662957))) (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 4465183) (leaf 53689057392))) (.fork (leaf 455858856691) (.fork (leaf 42951385169) (leaf 132504104607917)))))) (.fork (.fork (.fork (.fork (leaf 16476112489837125755) (leaf 4309323)) (.fork (leaf 56695539) (.fork (leaf 127008962797667) (leaf 54712833)))) (.fork (.fork (leaf 4309289) (.fork (leaf 137997233135739) (leaf 141303956283609))) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 42280214599) (leaf 4440541))))) (.fork (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (leaf 124801482776643) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 132506789388489))) (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 441898509007)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 88521223397525)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 451026428647) (leaf 4473337))))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 58384753) (leaf 841863304062557166928214507588))) (.fork (leaf 139105067032699) (.fork (leaf 4358523) (leaf 124807791796355)))) (.fork (.fork (leaf 50064736314) (.fork (leaf 55237185) (leaf 40266702889))) (.fork (leaf 109411541508227) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 66526963769429) (.fork (leaf 114912455614661) (leaf 136904835670185)))) (.fork (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 443375084243))) (.fork (leaf 57990033) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))) (.fork (leaf 5218508) (.fork (leaf 66524279136309) (leaf 4489713)))) (.fork (.fork (leaf 97318390276241) (.fork (leaf 67626072694811) (leaf 1267728283084220674327277469824))) (.fork (leaf 119311307448473) (.fork (leaf 127008827564131) (leaf 4227369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4440571)) (.fork (leaf 121510330671253) (.fork (leaf 4555237) (leaf 454113813233)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 767577834835439091427274276902) (leaf 92919001325703))) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 461630923525) (leaf 445120127705))))) (.fork (.fork (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (leaf 136904835915945) (.fork (leaf 457335431929) (leaf 4571575)))) (.fork (.fork (leaf 649) (.fork (leaf 30239724216359) (leaf 139104664461493))) (.fork (leaf 123708011454617) (.fork (leaf 577) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 4325715))) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 58384737) (leaf 4342101))))) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (leaf 65427854876743) (.fork (leaf 117110136348821) (leaf 4440501)))) (.fork (.fork (leaf 4260209) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (leaf 106115557138605) (.fork (leaf 4366867) (leaf 141302345474265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58039191) (leaf 66528037642313)) (.fork (leaf 119311441272983) (.fork (leaf 643) (leaf 53762445)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (leaf 464584073995) (.fork (leaf 47380054034) (leaf 125909316690019))))) (.fork (.fork (.fork (leaf 54843921) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (leaf 62129454243913) (.fork (leaf 118207768879239) (leaf 633)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 99517815234611)))))) (.fork (.fork (.fork (.fork (leaf 89619258433539) (.fork (leaf 62129856897071) (leaf 4309321))) (.fork (leaf 132507057823917) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (leaf 1105924) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (leaf 7129) (.fork (leaf 136904835899561) (leaf 458677773053))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 657) (leaf 473711993635))) (.fork (leaf 138003542139035) (.fork (leaf 86322065875085) (leaf 56924943)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4407779) (leaf 4456849))) (.fork (leaf 140204577906811) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [2432231888811823126,8451416384296690532723298358,147384471649,4476666847251496850742610890859,4476647504438383016675815592044,36775956589,38923702382,45366939759,49125494896,52884050033,53420986482,53957922931,54494859380,55568732277,56105668726,56642605175,57179541624,57716478073,58253414522,59327287419,59864223868,60401160317,62548906110,64696651903,66844397697,971639856499861124911235,127989809984170758280,15624128417435795,1038482444534174224814231,303476245283290184458277047,1761687081148,120541450430,146312696000,148996395201,145238757570,147384996035,54766538949,281811264703101614960239757234191732934,117857095881,103009051139467647226060,121467608145554378962,281815159004974887521045105129060307156,244597424051107799771622916636940865750,252573684006177816238196290913606439127,8153984033592630577723019482,4482700129461215894136961126892461297884,281815158975264327168581929053797486813,148461097182,150606221536,1840079802593,3644632100508856551023087980779,15324652449206511,1797660381426,15320253865824499,1798735696124,150605697277,126769088193474859263,1846523040001,1834710438148,15223485031092493,281811021314183953288591506789509632272,337644682622688423273093138116352282897,121467801659600867602,15421421283807508,123125328636371276058,15131114779873563,119089606531404501278,126764729727234609439,4721985020816235739213540194724495855909,3268289863133344097525284802854,70581075010332554258768285503786,1051739546661867618930990,15025548778311993,148458737991,114098475336,673538884179569152825198728789557203114784662812889421,122296565148254540113,135573836115,127161046494980149589,1051739115552189626388822,8398524109233535368553402711,8345329897430965788102201688,978428438462971334725977,126372767029025149274,991415198492441991811419,994661897507008910823772,38682441475266792854423040603865357403099494,1051738754028333201690998,128386126751916298617,8451413137669663191098036604,1041729071504341245628801,121503834854666342787,126764681347112178052,123918058929422537094,4971874301383395579727426818439,8451413137669733559842214280,121936281575574475145,150607008138,3367337155829698736964179202443,69235813985132034476676201386391,1870148243867,41945271053836209382297112546185629,69235813985132070505473220350367,70581075010332608579074835452323,225985960004830868458990729612585734564,15623750214062503,271179793743935201531046476141237637551,145237971377,14981562944295346,120674974606304743860,69235813991036703948119510979001,70525661661023181162414181553553287766111602086337,4736615763168766612058005986942802563523,4692738435204877347167925724912848835012,120540926405,65443336313469040970208368497095,133427139016,93181479624075225660707078188822138465730928054734,135576195535,69235815202176403069772645077457,69235818830280045900932190638548,549169008486529847832570688017600991,147387617760,43893531317140859200334999466349026,297767761025218769955777777254577213925,281815078043705989663732045959830704615,15623756119839208,121900248380509000169,244597423456874819511909412645270721002,46710264299,32534807464790994680689261532156396,148457951725,127596536656289436146,249914985150582943811691784691282252276,1038482426519775446143479,297762730957926503398663511738679300600,244597423605445758851427121000583959033,24015571421208787734643801228251645,1798197318142,122296560900822831615]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1177316854254523603765176862613617378881756887277130211210083706961016827880659006432902007501787253222618106651589896940793314396547991876885635608863528773738482960867224435617748826720153549495646732897206851324281661820711778946590570504795008488967291277247525152336042618034532396403663005802174221877849151573228965265697679879705237464331766668558450179622149913979854516709829612675641671007319792490166060557277363789348484764726203000269857185466814734186137472304249492880165468038308647623550983328212435872071482283781281318235010522652670030967953763004183373118153531373413984640861309856453690868864407780456256414004131553484332798566204550591293286198646165145251425369797072651212961883719420435582975584704484589463828317906512901260256904366782620125932184883002749159471211917075531255167754469002560789519492780669099851635560459167124644513757827006303965198958868255280024133398970957397928194521970259945225250835758809227400896713709334980223075434045254080683924691704560497305506534472227930610902604258447726819572483368795625154432034834386294513845031077511583926174499249273012989229488266174507339549862153142929798949964051548103001304837538588859076138884377392372195900799455387620625406993769814740911938000817105334340669297015227521951387600269601609610995375588886961116888248445418905120577408665607368224720004537887611304762953313920918413627411091046952683473163888078663961678578329317420246068164666462215911609350654385988461862150451253049294955899071596973651872907041016886087716847480332240066210686751124663409535541366897806365950227371552830873960418814147011368069012485366380780733313577077634168442084135981565997512426833833117070166137077894153986747701374500003202403287109123316110370794088512999221969883625403010917258934849289014761679284873459264794829890185881839908815302599935256605732353806029112605440838444823636567293968454995189407759512606357329817365766042523899341097632386514372627128891904419374602672314360663482756958785168521379201433253829563201893405021025717916973035219724680130322176359855811371062841685248905528802622774571238231447275216449250927601019072412411148352438958708237348723313870480766664206222567999216260533916435093952804215108059281699965006257339496103689736807928139705187820399265994175884107376566184690622722701241187181209564512373565118146697579649073926786699838427337662836345791322234669879505797277810159062651262251953900600241300907448124507992771254042529716798833163415796691743606636728491686966640668654668016105053248854502120465594392469774731057216423996035106184817300636848426184823265913572110866711928341412968241229894524915996215750940724011816677828756865243737212703212325148372637801564485976729177090401404510447130430133142249622173566353744964877814983849741028847236625258790698607969016757526170767264894990664466790598426231990789431910440052606457314429429917071162543761668610644175012307233627443969059391750831558543902912934208490707758867098822365492616925052835796107074568475914059751138075588870648217857686485952042357596827216656101646489560228946124995786165077775959095970582431655046330101679551550840764744139913792883404032653440502686728615397512141456803293083090684769344167108082368128152533934323529876990149932333743612829119628323410456659680603223314020856598749581344975397965825320479008592798510455627346667085223788227650371652586227456426632356620051829805714749182090602979315229850012192545785112262742418766173020990363010090)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1038482372476579113144856,1845986103834,1857798705691,65442653266986685524262808293930,8207659807780135383183833690955486638293357111,4575714142308980677426222142008,4991683760158820886944415486521,25151445798269497118827035401327163,2432231873779438140,2432231880221889085,128386078372599272003,124314375698778886759,4338039321449963725856814862956,123918058931033346670,4912455596463784758257938600559,297767842154853557047076794422966358641,303467979844908465599124086,38682441475266792854423040459743572257477240,2931588308253025844315112641146,29857420400348812579478538015904379,27585869709377320450984302746440318,30506536735829361033118351235912319,34400759437766595860423767918645889,24015403004543931401038843736167042,38782482959815263049639250856088196,297767842154857184562459473043582358149,4912437462133768681051288769158,3644650234838908665829292249737,3248480404358026903089244672650,4595504256057592763350442840715,3644650234838872628229737812620,3644650234838908665822849798797,3486193907448908483642564022927,4991683760158784831759117456016,4991683760158820886948710453905,3723878398533908756920509665939,4516285765982812925730270483092,4654951975344502349295367426709,4635142516864261006841076126358,4991675297235325671585865274007,3723878398533872701730916668057,4338039320564501984921908875930,3961620920271913868842934473371,3961659608259595000986596545180,3961659608259595000986596676253,4912455596463820795857493037726,27585315112239720600590357585597087,29856974738307892383682901658997408,1810548298403,1834173502116,1869611307685,1881960845990,1894310384295,44461379309302662587322272380752552,44785977091124784314196519618745001,44786076203709068153779755927016106,44461557650050641426996599906439851,578212002633638396551788109022761644,2874872264247390952104575085562689161171630,146312172207,146312368816,146312958641,44217990394058842542234905365320371,44218069622222537542325996582736565,44218049870799285927118155486925495,44218168734806821381909232891007673,139866051261,42269433000960491897992718200410815,138791326400,41944914447302065171209562179834562,145239282371,145240068804,43893095480028267547037878207058630,43893650181148394655126076870431432,150606680777,45515688248320401180953658309939915,2891205817859595998350817066719414035321549,43081085991640702926038158618202831,44542568424457712653901311507501777,148459655890,44867027501375695995801217406472916,148998492885,140940972758,142012093143,142013141720,142013272793,142013207258,126296249811261002461,126332283006326477534,69235813992955435547764557419233,37197079028400092249661977498995652961604323,123125328637445149413,36962998660951939142250800645802330245305064,124314472455802131177,127989809983096885994,8615846824533484254498001643,123125280256248845037,2480176932285131070228655240519219091785588383257328,36843219267795729181776880734129774940721908,36843219267795768795858137866298572786438904,554523564621893003380777224298435322,37436645790080407637435430861642761578320636,124710789224084607743,125539504332078912257,125503519518209741570,125539552713275216643,4586521565253371375722615702271308927750,127125013299914674952,127989761602974454537,119053577583770800907,536106255205042070841282010762285836,8094992082995823901033992977,120711007801370219284,543652193074331871110774166021542678,546977864466101128652334401276973848,36472992052585609469737219363277668569781020,3049092192575986951805936803254530428998430,2967424424514961720574726897470906058248993,3010980567480841843898038847222172389315364,3021869603222311874728866834659988972081959,4476666850645769824497083454249,4476665639506340921022762554155,27422946905149826026989548906582830,304413576891686010984105447355374998321,38620203875945421084130091742368563,34401264526975211570229864595395381,34401264526975211570229864594412343,281815159004980933183323050757121479481,34401264523347696187571036261454650,34400789154372610601545474997752636,297767842154864438117377160818630595389,297767842154864438560189097180766671678,26773998937976510772478590708945727,40729594281769217737377141439009600,34401254644007079032566122948039491,220661827365028850651958753277446886213,3005544026357473576047363135114132470993735,3049100169323353699370675084865398802060105,362234994638955640049776236956856423247,2967429742644047912125308513112351477240658,2967432401262328468139465179081774431310677,2836744687442572381413774947629590805648216,1388512248159575844715641113946952346637149,1050912258384876745963869375187956325684065,10036511483484046948331575524453197136712700771,8609122227331922005555764452183535065703125864,128285350109823019194969492106852176748,220668399459952862018772237913366631278,34400878286055439148925267734696815,64551319513739737086338862781296,536331906920241960295551676934099825,69909253375505328485190044750708,8533844406189608695457747830,271180036964486970131713954655714939767,8207183557138646914501284728,536106205683813721967218330374869883,37212347222892514637212996701470864545583997,1051738321682768973370245,69451851455214804730135746548616,8615833542823685997053449106,69909257002875334939249959605142,8615847119681389467405226903,29856974733472189069246165476152217,4599141604304248886529527395921359377306,34401432883192891425335827228758941,281816538684202956582497904731472630686,281816538684202956434923952141796217759,8315993670693051880072975269,8534839054684247048303481769,36711272116292291327267927368155087505560494,985574056089770304439594369315493324264373,35977481770023528883207657049017334353728438,70580908382810644895949970019257,1048517509072986083398586,559878120758468183801602772959040448,1393962083591657975272665940582864705295298,36472992052585668895694808339989382037312451,559878120776602071095822210579633092,2439314167962716772951626198374783740023749,34401432944848993723449451262186438,565394975812547989158280073147683785,8424816769656296485252338635,8478009210553350222332924878,658560318515705160008296009703722559315198462221194192,2945651004599384541626406700688271872791505,1041729107541934894617556,1048517509358860717888469,69909257002875335211928843457495,576495772315336434556851234006438872,29856826167367962137818616701555673,93546453385868145615297075396640019069253812491227,27585225986601521151303505958015964,308768000409546273543840592496211931698878583776,69909260629505039838295317287907,297767842154857184562441458645072876516,225978901399467791160198382917081764837,38803245693227757678422257308210083428471784,2967432401262328474184094277154920304841705,2967432401262328474184832146917868686906346,570911811031785120832488057880515565,570911811031784087796805531636143089,29856974740725743986883362989511666,2603980011265027247874289103612081790124677924918262,297762730888598233683335595109912679415,4736714105253993813023297030399788979192,196734100451948944288804873913742070778,2967432401262328468139464476502626952713211,36707063115437970367863607485381332990792700,7879799745329557749259932669,985574056089770304439594279225908862882815]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10906694018688567695757488998351375245462197311235030296319921380700269125784399491901937927147758408089773842908984654831181586877390731095490046439950265619199412948358034074618844652150392609939457470644106933165752037301953086336793010510348523834154814657998566187294025953105380905303888608797528189907845649057509787126519071767647163714545421095909091392475023581366071963660754220891381578070985332014658987743460886423272857228756498241825067526887741705812151116974535652491995465239641026516237714750863607583335809955588100858190520182286360330780603995980130610250540139503363129944295948770515576806534757099952480799300034925821438792958480970540815306602862426813428274472546368733267648809947799778155188679040269720048691023871131053711367907141335015042274588315935941639593810943738051865089879533939999190742485825138295974460004052553371888536872036295958486479879824285726627603446819264781631999383150130121209043274445272280039912199328879218657881432182684521452573362728309135107061435988779071497989371033494652999021422716420590788852053641074521664125653803337289371576003405010532304240054075947324216351502333557987273326708181445506293688398555839258382798560385123855072834177183362396492713712034844475910606670368148588049931795960745636448661729916588730253116410786492635091464098189706267180491465855371519730397905466775685086507610132095915128816008419611172367766472924296287094051605363475837052886302189197682189392255470650190369508493974777894873394134116371671174412660634880353086273672694274049072347310810983084701978251448217721451844394160637790026300813818607417715676157742147698813431825907002123844597741126998977825950334548762950907494615298554341525843757443775654454429371149514790056120361005122222330204053698134927743242538133168980501323402895674387010076795924763982745994038129045241322391557379097865585915464501165033151284513586726393294781016180245967410997067882974912206419206714987023728690845643286445557594065664133113688979127084899659435195750294089557975146949162427630667668964153421043767617432842281161449045321551462006687238328602378508220836408502055097043192128493473133231413068315672855831859502757599743123142375034459424383231191579887680220321533678245575208793419683659325134798979672960688108278857604209567952876099570451049964657909829843164691332009863318017054179074442268397254293251474050255314426558399884642347095620565918446844212425939718069635774743956128515975512809781572236446956132487245845916601229448357603796949645957951619831846810470967785678475893785861213316475299692197276546012946185842348485425354247220755755825449626403692690460495128028065864897763196257237951518699754540778578721984196021060853567267831004379405629676981700409369098856910764385425113304882487342932433037500260033461789432409599774515505212665152000529044221521475240714478322444578090478622288003348819363825261696844044759739479203705105642970324173161810095220282269599826386658724317508103401949561981319785734525901747683411077516869096710989462264839014487613091455676050460950009636707495782153880958095378060997447477329732801662723616061815614063782692281328113373661213290110535586758294767024182675405833354422414748616742993330436641303588538943363533327141478376279557389036387361816986635041692998797846062878098459507017818245989062841271459843157787932658007001666331559088267098883233905213058000499987232406217457876115657578117603793533577580067949620884286826404385957350378986733594742058668779625822943900708002310781907787117937606613151292685257152080214608435103340522020069390062682689504855752342784744782439058774547759865052905640427391003629924575478673828388497142810360460612432890726713327710682805742362580634599219713344867832555014720697222863940058048221693402)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [128285187791122649653792648338102817794,362234994718233369408034506071582577669,34400759437766595860423767918613510,4199311454657918706149969073161,2967429076082324603288062675563905038324746,70525617059532784101078759544995407638872422355984,6106192650954706691718751085419825911500346727732819891233,34400957528725801172453352184943659,8615833542823565050775147565,536331471165348131841694912442373168,281812644075321763204773898692937880625,271180037251692689122361962511932855352,2521395088601176248318687021396449200154801662071872,1225158099356742522373697422176759520695372,24015403003335005581428613681812558,173086936721102476723399191274286866193139825959482280023122,281815159094112616011870430549858423893,2221485593217756065636497792787388205634660,8533844848983805534307718245,297767761025215142440395098633961215084,271177359656683338692977124710313366637,13364121469896076758275440515008726061928750348742854087791,2480459036722784841585312512556672337568788906087538,34400957516636542976307060436866238,32453915544714886650755825289893056,29856974723800044570495403303638209,29856974723800339592255804840252611,13364714111732348604591701054101844184423554263557134718153,126446507331,362234832528289651517136359332399617376,8507037007568299095548761454,15659812962783526569062085198845302,80390663881311664796666471794736194827880965707130,14686197878267918539238226717283707,546977864449176167177729589072991612,297767761025215142292821146044284802429,1159815909539947627893492074722896068220334,578199712603116866558250497722914223,28200850898289283646008266148387525381721521849628116155784540844849259848356760024699797345712,8615837084598515163938788785,37212286064288032692953817357993514710963636,2749643709685561103958167148714574402917813,28665295100893546461916454143847814976816837856353637085225780939563779077263466709287237162426,2432231875926922683,4453598765664889211439053914544022590924,3487245773196959366427681722402469898967764138343513638677456787274240242890015097772676582,162028266289792630470579142661785933361660410278830076433899,570896480361783624690214555511231982,2497266305552110165917420500536797512431738663572977,297767842768886324823196555219233150450,334986226591504511008185324701949400564,12163225639456806666106807687321028589210034975736367388150,1341088528850454624852004050854095286496013145727276536,249909548939921379580945111863378220537,29856974740725743986936139547645434,29856974723800339790471362243761660,27585275504202649700488755374364159]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 936236815126617923082600474134320491794357398187177778569505335893365680512121631301903891487961017181786158167783192916891276033830854203309677439598663509014414896463557558525147113739571850152302160474053852320534310257804507423812301059426854885796396805439557157358471869360361461266816036129587811577659697341778744354448992069173051522370465524582605146052270748270717324484984896612160788473959621480451322112984874443994410461409507869090338580807156743300150483059971911979031101839597805934233261106124506343986645972292747766349753274452380875218102247227901635697325091597400905193335044563915189352445882547308949925913771158084210939915886454819160583983152295310261631345716832544040891695887827341577959202640538634006837784649716528425259764120725048861725483376813768757363086129055647635784419292775773628137849745071649945583663017368642315363448460689414388738154283814489403537115704941245060018012712292614641050445276708418089895650982273492148433056860376100425700059576595668549212333684948311930810260914392727049964985380884479669753627784863271548342148819105213677764456475538347160777088564734527218201777241473292969943293394122084322938407886844815188057354262105258471131714607897701561545950457792740986797735484749671967692529575262585930577327797232044693531643363398661121150605623959284936984937087605340929325968479446790398339702360497552977629221184261439530694606271371425141917328024929756162631065906372715689826689156635349474604243518884160360435812178957889878003591850443100181351735775040282620770323118769972040038484701285415166236329195480106972827270265682762669823586230108819613174903906152504218059059305745642289699712785428220706972335482345818292032391561010170307957249556073671821159230389398761709256039864921641901393064214856718848352498737159459947226062411595695513419460064092950157131452740806963637960830128099237391059552585559997425735488057721905168536005850132196221444071519346769674549237413261720397789005023692541447859207764093743092858271920840339817452767955637312079334737272727043425936464466805202544685571698684023597971424150937188060357222709677554070659954208322198592619715080930070049003193406740437931657760152950633650825194870402618128653978996779073596731172278744228203613350338509655004305237213127145902890738236495982746538425715558639437681670166737183972121830374053779971383655549860779698223504292547977425557729983462826516634742974101411020697348795575136068000474011563213323874202155774373128167590676230359204456150213482333243777698911928741900147281334983655896074376903895669277038417019603980271089625989815908098117021366241974507115898329777900151011671385292987978778512035153804221118934132706787641943193135291930010847498423041903430005635812550559072497167347721404540825546144568952951670329586552710374989708358773479626459819524099599593338341941154324219478665743603461084979892530817508810479192006996531668426837035771696567097296945571104166686949289170742897805961357960812856690977078635344636133639485929860315130475785896504083209092655448522877041030608075332833614258635647938609087697331453352302102787054755715728965496992874892980)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3367343201196612512266693285376,34401264523347696187571032771794433,1631358829650352800327723979126577397204865651989124610,766338759793916995195297696270913834044454679795045894,2931567749430542671314674816519,2439314162932590058354257566241443509442056,90989004122527888791344183013264885447252287526410,218001829662727834747757170540064904715,4715995396577784991639513087570726369343963275470479492960441035186092461541500363754345552941959576276801045,8424813521750158885031613978,2967431071953203042390838193902156728079899,2945653000470262980729182219026523562546716,2983764625565408088637080175058881602229789,3005542697048348150298736149934514767762974,294861819739838462502290503202071885714492855839,234826097472986531153066299404377180291438405153681655912464220609966268210546079997377316833564193,307796251955655624590785868737170799366794745378,38312214258677607993025849657743033727030819,6242850098655195998223408347824985581975899037335076956621617764615643187254824,570911811031785120832593610996782635,34401264547526950503678560564975148,27585315107403574456169878897956397,4446990142873217510803502798383,36707051152386008303620751351139780700247602,2521466940747445184735869475533181681845990113252928,362235157135993127840170233060392801857,36347989610424589054654002088646210,4199335635830786269336103491139,69691383182590831029883487753796,24015393121575798863379501210179141,34400957528725801154438953674446406,29856974733472189069246165207651912,29856974740725743986883362721011273,109478883081388660803792398728524253986101138274508333011277387,9813313462074177831624325170201833363219519052,40891873363220322565869724802782797,1393962083348150193603015755314243566999118,2521099870269094650577984385575237635988344279242319,126764632968600557136,3347538578714851589891679163987,4536115777825319220749055137365,362234994638950804198923845641690584663,26773998929514030035090420015404633,2945651004599344926335928168654102345717338,64551319513739737136914518611548,230320499814614952320326220713527341066376937740931485717251303134338676090549934975232598819837540,1418091169582039409928548639903269593411019219286009037665965670,8533844848983805534306932328,1948302027946924211362908543518065224251196471994166376936426374841214576654482154709163387892713756267,235587985600253758570587903987573883822093582500448819805028454274520491507488591223281931908126321,29031961577119591647263838558093408412092816673308522670261266403412235668241210870868968838774,29031961576633753957444774286878371633063658615066075620953687728482180876227149592196185953915,281815889647099267244372945255337662079,1948301961189188159215324864877882053856408475655977045844414381807328850078899213653627654601160365702,1393962083348239341003060495250741535741575,69691375926674459633988532278924,1948302061325807656733935107473600554224531174979773219659032152621854937953509062665140898711990277774,1923695390474261730209605420953451218592107656203274921617344786088588923227475596609076809669797844625,126620033833682499971383605715987402168451388723624310736780127368906544415158433711305213966106313829206038164,313898260708782545712209878884870376852080662172,28754924684763060359705708178733365274307461732597981836217406822573873776103782391216666154653,8378064275358176847379196041114742341710481702220340943567377477441565424482062972961927901320867,29035268777613051174547036385503315724091244160032528452108315249484481383765796360418867910308,29035123061904783107060884858504608705585094726380344829227105193539251688033171688139836724903,1948302161446120920341562160557676590936633584071257782575346932464930854860949150257142238795748447916,8775347628233118469829705631822017941467405337491060354439981033327155213699249802243740163911985328105079045749839543,8774411970335980485076703397104947876191646017585606009130641981668424078294231811338960193242604779907166464542611139,11419370053895838861995490939502920824040462023,1948302161446124899777541535105810300793407383576332420665083397889798549234184278498434737646895994570,36672844929718195734998007997896395,24309140885626566414948165253199162035877811916,281815159173340778526134768151724005069,1948301961156591604643660943242891058047212316253145203159618886964691830431482339516946840246951188177,1631361387635002802742304345586505555779840617553237715,29031961576633753957444774286878371633063658615065897193198741878605460396286599748477748614883,302755962267039894992652452266494021011727554276,8207183557138646914501285605,747270356223921915156553677468826159856069274172684234390917481098217887465,2472506591164683164654126553410762443638145026201322,232556611241352685353604149135707444191911181517472238133397569165206170435297064560000287128000235,2967423095124686850580085631982524537345772,2945645023641746788918429657106891371812589,8262797686615782008771679982,2472506591164685823110118123242508251261061679912687,237829829235783712463858991997688399742599026373273176024766396296864892151357554162213143118452464,302790409734931267882000147081010126104597468913,24309168112203766376270893918418161478978868978,4542515388687220939129261473781052970739,304842078313136857976633837050013912269680908020,4391784957688227819338560207363955070709,1948301961189181194929160174342180328005365702464352734235648677439464324227000262668165578940173358852,23238612482852622938003934053403255117115987732,329669314529127012267132853587134617460,766340221161711724669823952412954028898298914500220798,8774371986013095712499057823939751746275216123667591780005372466515206489027425083466445395057720988641118823525750767,297767842768954025997260547760104413168,32453598575241921600385743707183089,3961619713264771834852264876021,40891863462119040783928672781080567,196734181878692968323995854476166862840,29032095855364756735770085046760139007131403249790441373671045089311903026174856397482967013372,8775361460286575530282201386630728763709396233587707004640230770854268120217503763809462008583915153876745952354736127]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10096315326140633077860943910937459086904190910135968591574114843239597576471545393332979897512618835094809219621206398994104161187488814961611546050638656902974004925408296927431242588090372500632476046207654494612378851394028048598185306044749162017741789231435407305663673461842859236927464253427105048411724304009865916012114780317607172658989067994797952980080385014741843007705048817179975067296079688711573375905787621801273595191403136713562511460928551693455614533408108956382176007593854732434906988447367878906665488983678867499080287357976672090174503088383539229970539901014050269667228013739346437168240717227493056072035787865465884786071686886067819722773168116862541181615824790125095238354800404980982814738416123076840434525400655071078677374232180844513029464891525549687046902798348997173517273019841944277186352831206569092133925987053042077973961576917691563372058561618422968829038261631328913407748827035710392471282763835715033354270430168825446988779290109667938459473443075207453475963498536620825928264887711963265235609008541011027855840974649991698151557484262445477693296416417064704857786456926627726459715270115715642200360406647297621876062374696066083151654215528660271935756851685197949241657683277090795558733511685496348851962546007904655526384732708654386045787796059131270555341365863749143476482895098452779696596835854215473546118504853237295474615951657184362511069973990149361566999128493032426429407400479977692032970719753622084500146950490867545907123839041722402325865278803866642171402258676877805338430407696685138127024065287336204807021448624736226693191304500326517600217039514847186068834957716256883109966361081325914236075379423795769355129309087722446744825960296458453050901376305262944827271939681710910229858836807494082489771845411883546386956526534425430528194060630754791848743851704479919431452296242621375294887863337269799232848322329485279091348756741475753321616919364279609317529818788684455303076099923516226909414454355329131639574687021733772032802090068273680063087347979321826121317774099044492631004439806979733138007280440212169305182768749256903946683986466689444485324335934662571064525378301185229516643172055361074834612749780357151028019073257771710616688724556115322067602336648239411597428268897739044365020038914225998346384802930084618271417363020344406099474789567850352494511585727873070400269583902804485707355173826526013261657562587946359179796126787863403037251051705682468122566272727165422937947031419578423436696941040689613140050042867753056011470044901824628986479450031829711484592604154452469509740411324288522915205847981351783270851790368971303919733916492135708380697763011236275578654685787785651811837867551964455497893833619883055270937508443895455759826004882042321197376603268085467216833064920512962117434307741134989586965146360250841567386674864248986206618126775304479290775875464122920187680594963947158692569923081675556781146469164068095261038615429200807785560271985990228437800449452820922028887238587438470515167147700524990410276586676736401338462269224747580411582922926855640026811854019272249045375036616424420936637471193984739006246488548795991578856397788907390636349915793603341273879601176503797367442648)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [130748331338362331874654558657702084575224162990861204917034162332687691169181544448788140449967631524413151243,51428221709605346413512147280047970172886074761875486157052202,130748331344104632741258633504867671205345381621038288911793488348686479312420495326652378049748395042998950332,8774410014054999244376104279794771092781692217545736358346389083903504078162165012224948259461536937367869275181783494,71879956985238672033671990611230307971342880544541133794677100874498465389702880353215663164964714293369617258753246206417,71879657775652450813852780804101334176603908191228528241227692659901680644374980527950209995527224742518147941666243320290,1071090330323864223384698693782094443566082430760867961589369023848317044725348064439613665368494603531076572912116,71879660238277838088507731237768921640978708366727992046520959917961788929189876845052180882654994149339079083280090372607]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 229174359100135853316705454284155300595098839625964408496544448369465813559454732995555699433467747423138406724056115208250652331758282529858124708599691179014758037903764154701226119321242691240772924839012363478428021483450880254702804842394918290134942087916231760085253732605360327214197323293655311454494670658874747104105589495403685184104057194703180340714189262172521639130554439220036698929222505381317440931712814221831647270735351217706224433440530947502903980408212819325848512807229257000918664336009584964258659852883099782051507239766205788447320259543176699183163781590750662099167809772684176575085602693773351582768023604713743941318841694148143924720466031820364771513113755380344107277021663787613989388604796526580966601581593829152571746010905736279191214996503465884569615600541047025922444021101663783505042612284701042094511994138942090247106449490211664449048433607525814703801181612646456123450324960831396488647210563196664974437503416779573214113817991100395511875654996547140258846551025765108236331038178333514242024932591772489873089432947831473211474689473984949776700902820811715058004130382018246419337269397647117696861050799331878546318501969199675748751956525812161348903712128527653091431546690702407812164631508217117673441542149948479872426612959536982302436040060309849165864968912986637934453038799423101743792986610127169422317803712876817599997699625445614386216056450362123973621341084149893258584878108109665422572638256365766613671173512383005364979944968431603922787131397544684788809449679484950084005089605940925255528519490452793585394197253514423480399264220223404834153925849616310163629378423377446175742640542571636381633920899411901683006965477213102935980440340628016540402291417306635689609919797306693028163937471590597308844857104139767932195841694754816017183227324241137305941009024979164769962478592521659504474835575801638388223621172496410190499229724516629502629011644444959056186456045052034149545205915564777749802272719621074236467211776534864839404133773015415207138957263122627269570838684277067172270724274679790402028382869248628744021855645636588145091775513144110030789598424790208919907563375297838479313958256903137131811452917366670905012776902698913003468662899500350818780202979229222160040962540429164383746371977979944409469488352841107239527148076188940388836564048037338762228300977745037095225396543656416543138693987726562019156010745029196605357599208649727730610406420838649058860322696268848714731163524585291867027080759300738109434718404506703262322852648552134182529801851806216224533412645636180783808130539034949518982338226491898710326594856005013285461958306516011189161002832266465466890589647952666288015079555053179118948480172358891310609688645881688314165670027787857396499320)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [15960489665327433090167792804895273995999043333845361898415881645570038886249369396019878021409644197550825,227086120164842889086359417866652007903516685930636138310289209504993435720448,557336846411164882994439894582973389695244180157476785074141565206129820184923270249920514340925838222446101288951807660366598,1886785534554661969892036095485503088161204476586097097683799068669590149518669992472498919442112158480,230320499813122982611096860787061194321936475220630117264859259982017284159870456484194998693239578,1886785634691285446360958482335917453323973284735901619884066721588653723936866582780500169930211171107,244591987919657472651088220817162935076,28115295387344114088268659764045555947502011135330824861432347680928930118717324040697800661797,28115295388254740131499470266039053716325535622819453067238038081515717185782435424387742145318,163707095806919658788790017937275737327956582177578,329669314529127011824483075406943394603,230320499823069447339292593630168839284872892022639241039047884634479955556194309675646682281384753,38803199170247925010986973952662101699304248,184169367571315322725134444112179844047429137701691,40891873370475058345429379814431549,766318296094605451030053127822903878407445277968177991,11419244798079120831318392230103680640201268040,297767842154857184857697454617018768201,2439314162932590055935668003166453462211402,237829841470435504972404187924023505154361715695773098102849305960223853094570519101955405202430795,364227619351339521777240319004015729487,93547479535968531620731754838656181510778814208851,36348613544293942338454814940207956,2439312173633945272344174482106995913530198,69691372300930018442830211554135,68633269364746990839343931432969288916591617738879373749814382151551616759879178745579952225636162392,8589247504806682855256202073,237095587778195006385090835567782910961575130052727770337202005575806639158769345644606860663298907,68906775915304126959389013505210074142525788198342470619749404498624780136549296959785751719364893532,69691377136633296910143003401053,70273807589775005743527957752707058056507417631169159920495531870772491949027921177397160930736970590,38313243082525767351176026633343068502334303,69453621983529977247137418002672126064091855723364174968379485268612832383937700512379960757200198496,575683031808811644487245249947598433757808017025205016230522498051005686179569134727868882564553698810722,38313243082525767351178093281168873294502755,8478225339785099128748668579323036195504411644241912286346784433235284349848104208168451286604644,570911791224741243513593725497482086,15543233682906496532791749385543425969393275299122967921371886434320898329211817892741,8378031676315956958555108025413235257118937874087313239009062441484561400269968353488065085414280,37731447119466179081221938844049885461371810721314938790373270120471981411735057488031165605803568688435673799604,2532121943544939048548284603406722104545091154466222951383309841091329283739329216791369037564190363961135489264455359459,37731447119466179081221938844049885461371810721314942406081955408510729687455761182288770372556001573206797425644,202076910501877637690314281862264480996085681200111,168668521603458454379557347140301283679203443793096094653434,2521395088165634750832345169924438275646192579877883,751371886856770049442845380940551832683478183792352255]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 159057689406634305176160091563626884931101815014366859866965337403473073325961516862240553249576382287775783090120817128514659220166330554284236186558831582814170311977076151693901792183133583845697911880854365712918517743680182874106808304979320055692987856412902164893845035867153362115636990306928356364530135769559572522143245262471344372601184692740732147728418400956875988234585379971669076998159007662410977793349953567123042981001179709911039845424932752780966821003470187867800046345776417573622474196140930235955944251788881488437474087263060506535687670108724258388871964458873486742884537027299485781734966375901835532517590804665679127413598089541935281798104146033726310134076774447285953345119337959270316429533389862199824572313326294751860592984428603619426929487266311291996540749338615507911203982137058822772240450284747667625974890102792498516013897395448775529098858465162076581427269485062994656482319931587929139186451070664054496244507082710934067474670938320288777615576313993952035367543902298290017643189541415815705012904347975851325705842762000393925568907308180425796068972319641932882155779595720698380149112716105667702971190601102868645433083377997070518140757948863622616494559116297797186430760925868723363134651487301592190614186426901497610080184771122454396344298130517275942931361225059737071615020533522977751556313758377704278636148502564334853789611238646578898501213888305852518336587410825197339127444483966490716282855982232627547509955591308863609894023208710040481743925463388499144169900972366238376868011217408674772379110251574444438628854786257183943085498659201782061951683190402949300284947608425765036809837170138862824615164525448582705867439649426755012147016457445355676806407408024458890105353341296793217900825611254391542552961184143647230777875538263219916716175210683327771719453989523375201793929971321518322965775283544605433481994289143662774972058122810762515355431851126551265803915378675446696541293849473346694757239191798116823748490583134318920607292645631120606040989303321388685087984026539923169577121803911205149131976763064077792637732851916289063693849914768790666215409209518043366797031785583352658675041570918313501233741702607839349579451575908267137450329658936932922729761930717303887362047564108781342033264724016496536619877457861414215650651636427101811289758881087055845884547515330655256236068864139583799852545896288952964166840894800554782084200092345479770084044063054702239261333881765746930078439952185191756812682813219498544772975357212173746251858167072476028220055616444927968274569296531556690913982470531012071611126078316323864395864589853194742875413630325194167297001669748855011979682890818258513741877869675249220966971867894375669958044515640439431561750467985310799338293549472194990022812408163623567046426794836831736955406469310136898384283215735285421489892867409046036362855122108070137099980039697689164841940577832006)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [271180037053622282836773182719180676272,562242375604304359573452753484992466291365187187715452766020150673363361932763697150422031654168253537572,8220461281537207920782970925067998992188324942847310371256894104753806212017709261151862859145165198153850149,28115295387344114088268659764045555947502011135330824861432347680928930118717324040697800662323,309096916643018727466472791467261766918407457591924668764069327806706386446783553883172999762046794814135918030593368,297767599320549958674641280493946936712,281815159173340778526170805745641299337,372869223916701303866141886731736063371,665272820995208136271019470893368020706326233229940224583856075088304197960050300013865619857839203917196,736944652744897871008857623871558237606218889141449009700655726319145537837815450266053699642530631622029,745903631713609087851087392993832014718705471130387607840255682723000705322536094047577209615617060085134,763821589651031521535546931238379568943678635108264804119455595530711040291977381610624229561789917011343,826534442432010039431155315094296008731084709030834991096655290357697212685021888081288799373394916253072,844452400369432473115614853338843562956057873008712187375855203165407547654463175644335819319567773179281,220668398816234923693638457698336021907,4676909069105394925903251599885962681749,28115295387769072908443037998309188239619655896158851357475003201202764083347709353086440021400,4671454717539380773136313500461002237674183954194901892765732526618953008212479174167556503740233197217755376264839385374603189674,37731153500122914669081639020747056521684875763701951690861368638782343699355276454758192773698344202371703348653,35992595756949601269140509787196252011732398,1047492174499193675142557224635336704063118507988114864704962247630953159727746273653410461376032574872125161184698,68470278517257658606391325669607342367185589593768235674419185801118305854906197128838045304785864205196857127520746708479]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 17860962951548963392598313927318865807650722153909704430762978024669339741653760735784709241971696313472002318924101270872801585550384685333040694339578937279222831838806324552300627890936085210900111695887796333578632530458390621033582654500864513748119140510303587166802876867404164584773117238221550880095844883678442068622821651872648712922500761394380745155430053818653106273571159006870105667163908476561569031978905885730011501654862783336243459270915454812710978806662178120553048184343103654585769891023804190326312597696778234873133591688140946183991817203527248729510723859635430280312588702688627804106140397819475060060004010377627030410245974133845491607551485909450849719572714312781863633557847811648447027597486751773685799537403993396534547156559753306791506683176478718385592063279822882896576967601148555867330658932663687227384617625440262741981870151417585945624576202733746903319427849504882656964787971999610418092147841149317199712331533043533872845262087476350421069835886117112673278199781388242927133484823429603313145618622875321198105148165761676974224163031407456577183266619912825553508796055053067038116872736962300452771120583441553856786836046890299455021175731196611093743360944381622038512309911779062796966521041952930288704832797040571302855543789264943788109568304504944564897349093502562538978489661148816106216414768241591725466679628894985210742272272390467390454153775773829320627149194058116603565902089601607114738459778422213753212308197320404456266648808171073350589624497317347403083375420699413121120523954861483945766303902690260349524910187738827519793735855094218752574272574510018061286488536538890919604142302277044729732944137492305703704076965576320109832065710286277039100758897700408628911542565756619063351755126224628572625431917815390742650837851208465901977000816736949348290195806205474026211926479950540562091822796476486075615368900818572019751088182373713707935574828333152048103552989162691644376373821201769416289282240703402509486231270899169587993850266121028081892571300030190736361430166838496719066005317754230149063319166077954482564003093552206787973873503233973974363511156544483937796259783066669384008318526273563523208648214025188881531529029575467715156184124915277172178042507035979467196450184239672502891641672470270858814597912705390874812651652123178812995641554468042023753859654067397781003421366154036291545663090942752610779629705256485706128896089508041810752526111517476689556002534117752978056481156260855511871520384096786407418684345030268001217920335431924323440026051441105967602384055652638157100401797807521284710603700968685770365387857552068928669431739517922333344592234563181810344707732566791684384682388532199171649222248009941821140965585277659396480943713116673934130264435866002232076003218764526412375829097723678895729001982872362900282827928752753345852)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8581055893112035298863813783448422141044043652871857203963323942084758687599262450056804030306430456799326759158914637,5527938973809995756627547934707833243942629331424404363039630547311396540494297858785212764261862172792733827896499609171,671103149442789366964889480035771704126436609450620544381669525687105135775961249253846350718143757336795164732137047,28115295387344114088268659764045555947502011135330824861432347680928930118717324040697800662616,2532094848802872663811004717940407394514063378481734647113562180821736009161519946877885840128757350754284705555945725531,38268559077011666161793998428846550015813897098940647852137604661829881685795860631022332156909858263715572935645137833695543134625379,230320507972705929640961881802755887169974204376804091172842303506961951517537934873970206094499428,2532094848802872663811004717940407394514063378482286881192638297336639699602521458057326289284658846362133595029512494693,2532094848802872663811004717940407394514063378482286854226109410991373841255596698592580096585903032392601923566243520104,20742921001393132861939750649367817375859207196529607234704670408824959477906337184463171196966129748890857285515563394768489,20742921001393132861939750649367817375859207196522370229127338146610716539203392907992689812555136847789650421603123995975275,2532094848802872663811004717940407394514063380292642595384401149911186765874777115516736571544841578903185359504811335278,8151566181430924388969848431,1057713031819425397350332244192563898806257478440963872782280377939061333405045049599364479417003088267720142200432,20742921001393132861939750649367817375859207196522370229127338140986016497613844424943589942452328276162255370170269536722545,37731153500122914669081639020747056521684875763701950686647702593535926863489323357302376674636697870480514850419,130359874496331017756381601302250129701805627681296344302344458702653185155270482947307175390279171489436638836,1027200766536986827988525282953031093161063461127970028054923912010500779778177343997109338197913875951869824704118,8414828679470996089687011583025941270303863502824540642808348706024522098628013374385737758411929366118073210903830136,4605853698745472982065629763274787173057235810998773031952447502464770028519305806642387613469146101365972601,671103149314337765709437549560338850800430204876660712131472782487752751740144170047304690539761071414296930779504251,666177898539788455807902669547820899074795237467852531297979245812222036518707018720877907257900456959196102280715901,679722789420285787595697419510158708363769781115886355998053130098153057523957095466874051454692449079166048164486787,65442653266986685524262808297092,8153984328218058826672086661,37731153500128109656616564310191928090055611553515802229277045796893975937685334349832618299648851589175764426374,125390718571409524823531681046276409481523387176164099966771894912237157272807649733150579414814355960635694727,1033814262450080129742486033070571118882069357442658217142935569246063239503081356550746443671817186069896050613896,1057713050174133559497437749710803388064658337647848722821174131762807362911265896120731966969383219329254373301897,37731153500122914669081639020747056521684875790665189969728417442655200458937394702326410899542487698641371897482,8664786058560177887703084417542893854809698058802891637010995780711633669157427682167057483105175468795461617320042123,2447661063330052499917770501199983807378297463873164,309093609473006916969116786857959887025642502697985106166281212681865355780177702314326818821538858730850221719395981,35992595756949601269140509787196252011732622,304843047437315495980539114947145404668167954066,309093609473006916969116786857959887025642502256138535301835705123449518340448910748275006206024696556007245542956691,316485093418293287369428273183453156474197262899560439673580818538174656390108633108166109462051786836082421879905940,309093609473006916969116786857959887025642502256138535300831270760079415786654216638879879910982029948218905001565845,309093609473006916969116786857959887025642502256246363568164453972911121676959298628990535585941218697543195541216918,69610099754461496045737410384519010216703465898647899716162425244928904820432498461211710168423881295190346547469484138136,309093609473006916969116786857959887025642502256017204021493673471793247140775688184385440279292703578956998014770841,68034283009175400756156120035440834854150989465878955592180726037691519205892861310507265191256259619720783557232743784090,20742921001393132861939750649367817375859207196526894130676171392139375705482785895692724359023658427903829460695430553771676,4565026524488221506925381749390730760625998554969391038780632218297496114291678161392580678358362818403463498179369534637675224738,1886785534489473833313598565543286138622792861949845978430159345786537735238367900841669828787562454691,1886785534522069394270684300011810536363716364610235957693256853288801709099935105950832265598884486828,20743062255129937262584033435704211550650605534607460985905737929841576039453160385120982548220524523491365044845914418683609,69610099754611674283595303827420206127146403655346510433197232437831195677100221698889094666795115907511372561609706807003,8497327532225483433092961074683599036599864619349188515508237656547310151715756826733577410234351530302087275504312032,1886785534522069394270684318105207957146654426009273603385144088659411902328999891676285532143177801441,2967419107278430314271948121839390065532658,37731153500122914669081639020747056521684875763701950686525090976913733696061748170255547697377290165187265011459,313496047049560163988129395142515570075506494490907804719745141538379453773544257717580966491310953822782959683049645270692778154286751542,2532094848802872663811004717940407394514063378482286800304569768614660174339433800208070755212620821821702232500015832887,204621648563713196595010806372658126017259879112509,1037271317131921024235561623930129023646026514516855182533388226802592132130370039297382869858628375546089097502582,15456548739576649231602195742458898021522223049379519044735865647801844324158390024086617877615876067401592,1886785534554665948842348239740198952955850585412105446069939583502048921976416765812966346497386979193,20742921001393132861939750649367817375859207211357327036961309151675729491400352483176759277777467348961839684717626393730939,294727884553694346387239138638987460852981014396,309093609473006916969116786857959887025642502256246363568164453957943883587492153862692781556824275422677303883308928,309093609473006916969116786857959887025642502256138525427803926832844259562919165064461752204975248078171911489691522,70273807622367581364879735133002189071057468207992654218392264760812303028684482404750400064181084041,368957153560929763471007867492092406029008741402067912191795792151754471465881803674022368006852838333404605994568354191074500534,69610099754461367558297778400678286526516144338142709982347822968844600785283266453296672082380538389940562721895920803781,2432104338483879878,313496019306613392336675502118603279054000171594616482161399110293002644852325516731534240311861789604680362517791264549007183527192666082,38268557046082466045954544181412194150965268369273142463759793610708736142325076384618240134884114448041766967572059822920122421583866,69618039260363700383416454124950081876143942581944766754023447949654596504645316735929965422234238895999874391199507914751]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 179314682655892067860034678683746134608002100543266496169689717782718462195973902741833474354497981570650019896411088917197354662316361196113012668447260365567594466333234611451574347608865842853636451362719775107767878410444917008212990682609536678138846391115738775256317074950915911952298640085161732407028986506898742251506883024785674030605907330529441519609425167392248945717541916702166088836029742623969035706493241996673262239763163327078193077016591834016356779085761509717919948542739038870774331848468267538827093698514143099408465976344237799477325700820930472640776754359329618289341620062509720196443285050935569845777393259387396512649141407051001537621196544863547099861701185326132601186421599537974009266679203042733451959537411062701095457015169620428083136365117222800473775205642717993850709029762870982764659688460340614792500154771981675992671500537847860246934920710230680189197299375587674148135002471918690847894406632820462256487798111315797955270977515305536272788736023828267114593011207514328988716356234617710592078732335705951475554564585475663422818922455470292082727885281267304556767894070278096715515517976169912170613345488121404590873709026649912882647886276493009844393529913539316293728551297742706573844463708944632386637615583963216839719036817677223095177411931088205269887861925749038251341024737539997619995333551826512725437868259688923316739506704930527299375484474663110815512518206188799922145055050648336685084699478485287765788601587741568205346470321035462984311894466593331699670917137334075138849579795158580106321788625526615656280661126808790545985316909978821894955797394044974962598966055372438145689875955445149628722264616168459358038554351863678147234894376437564881087679232354034080730603533241943662469568530743565468507099468900028080455683161589623926671670226949667377698622043281559408268688725544684901035273705561444806806859780206570543383594264112620232159621533136860945284515919931578779993379843229114302435331398320127538387289075837350714970099565717818550341181927408639076569030841925935947099243870248306478099396275699630337808899756165113648344523515528065645061976339596791131655005787147902291841327370062599871024298621129024243388910223505234050425136128606969095743837790713798710792908394489393288258461052145796014971656448552619442323379568090834293311340602380341112700306903123765366429040585384257982838572542381603621053354270228070572839697364691225593394293302288724158365149655187477619239223935237833467728597276927461337523643765826303673291119378695378652820913353163584456679193379367837589029698315594702606369142955428242210296654528573898078812139725726717371378999642022690977064824230314517504914282456557726553321456084305325859208010462354714559375134972548004795382224369714791744873909556650407073322682416573319413218825658853258796061714292079577508397961728923824702289408387689752938798511311268599186354452189754605674066750656951853103568870560357257482017374877771378341644533615537388436616315748090145966244998844059912769676717900896860081318483280410900536737596963836169102484220908961328739336913314257655432880)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2542211320508375511745686088412130225028933236050270163154785167874975603783313466982017852676384397055496471969574002704,536106205683813721967218330374873107,309093609473006916969116786857959887025642502256138525427803926832844259562919165064461752204975248078171911489691670,271182714410914497495021633079165591577,309093609473006916969116786857959887025642502256246363568164453948964417527731086333249341944615432549911254339264540,2532094848802872663811004717940407394514063380292642460566566058554166197680528651599518971593227014235188890374867361827,543245613864299109956447762827550756,1037271317131921024235561623930129023646026514516855182533388226805880778450533530430889124246695879963387340365912,8497327532225452070377857580008850054148367438704382776983707323990179067630142510075787955718707383747250244261355672,1037271317163283739739537575604207413356000427588414338146584719818075904858951793031797888789132040415687039099202,25022830044923831867730439069622586573103538508,4671993068141093684335361359300462733423226502560786660968956688586451842230120223125195502533251718604280268318732783785405948245,1037271317131921024235561623930129023646026514516855182533388226802592132130370039297491812209305795812726340166039,1037271317131921024602716996261950010035072674626494889335178710401848938989894976753736738764150384780195206898108,8497326629944697036006114698758782897126380356047570169459715314052106211083719458681390862968870834676294282104644058,69610099752506958118962091612276765279506689592082628539207019519890498585325917153893627782820346251488766616786270527991,4718034933685022979273948188472028844231083536529260605982963873904148629591106166995352259777961629842000767691655980462177886719]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 19712773478292340568193654311754463403088727075992660985986175484785416339743445642311922512250962312974073607025865479240653627486597931701393222849473276473847224297853940664369678843210542353088010259235780593060935948007943406930241516673905012754467401383295348108352660894670177932836689529048918785045687600754180830100746936536840010575673641991930380583589867549875556614400706611805962932156837667668846027146622635240675027622629812681092336378077985721339561235719687519798144354922069634757071659739779649102942625180349780626620013118043029291143567411126443620264516483801408576761751387525510023852497320499339010294333724107223120191536229062726013993026681546816158303452850468697376908921376382604050883120618345549920996377492017564309712258861583614446843777565347975631790449698077245647574504180136338642282601013883634560089573012278983861691671886712811729264453081427576468949553954385505839636048824881106184417740980709333739186987345471083564461338224315676893445674768595644744139610499220982894176022196864814238625644430751288610399850404879077230646619465841744090376218990788108100470693071722750805244010659853443357015497877799145888663734458717381996952735209979468209199012473883300431452200805994022560202682740104360023627337656998730043011879484947506397926163956358880834288185311223969077235759344985380844317142580695820266615420671692542983140512640085558175550970740321570478097867698735902047066634633229135964231163034759893586058410923147758985157458368064203769628332489004195306734290119638545511334115659367049026113506607512651183079818345808287645942204491265640390433083542365793946091419348459449666867968977678629510912212402225982443199330076730666591352130749530832685019695287993565456569003134947645772898203654864841001545482606146977663397939897220996149372368177129387267860865073641492942155606437515405727870517217205778296912469149972136718273297714111925374161481152066171477606968717058386441878495234526689928504317258284351628772838285867025338933567872909328106092693889519278142445254556481006339550100712879324659161376364236560030860588593480968478569298801436018818618038841841552800078395887582684303197226393642819048989280435259310739141323571238754586561598611440101913183851084994129543488621371075832085254730258670853282861975198492004026400213792641344742420243218845452436963870907805575062829070766549792457335253342183819411979932412727102447660210120284186639258932613129798163299357085478232002591564857988816261637372028312760192977729932736582895086679269131943300221337501472596854183528528998873539438484682359564580070349937327621886930615741147166604276300861366370472691906232816511954026582761811062723345024890646811469781682056918392054112953039635737381932603956141936208379967106463785595924122673558429265486216818814279701923224020983644409582632385371092451293759576651520805043884062633151940111717400552)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [562238000335140744881058320712254293586088355834369790437884740059236102492153739223075685760127979332379]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 284 s9 8704 (Replay.Compact.unpack 284 8704 11126530399604809629047278209984102978983992810653539248212140197751770232719485590466096106565510495668604170406965251070767471563073877314077585973475655037896503256242652793506686159664603625280981741500433874823843202862686941663834281786244812685663348527334479728338359993631196281707241796154301883254445729138574791315125610853155824702330779853367540662509323022672890420026043179187378885543891227749893230477509610633658879063751994144080669208458653182284101452686199077203390348507199429692342386050661267039650962908261008578209381771405925869487779531587651715397543648025125709611358630740617471811610385443194549414397591654575605663331817937746196704720208048582655713459590933288622993046626241415472399208090327030619385872108522388794262910784246509738603593252720087079237408163454398211261348749298823109755738589334669891589389134487452449454231858205197828281959267099958080673835997382199438062502897034967355169808439519510005879983829565900277823771963925230879944877196770818698796335846805263703056025004204809367098174640153353562580427770391417275624354151379062452981737208025946366195646536036739687164099924871975709767661512553629501580759477098790623458946276478890372210678221973381041164611372614757824492901587275005834962771595533151578842390031752863522011497201939973484829070364262837922738038899675445823162536036646837368120142530773685608790394247104262104419397595338912837217896383366700579148027169083570455832349415749035875392682153212965404970086188184605237344086210938644730449551748610731274929780642089095470821851635551137615968466024944949165682135127328348)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496746644948939442551850226640883283553976433346871880 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 8987
  rw [show get s10 8987 = 3618503004345730155203496746644948939442551850226640883283553976433346871880 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496746644948939442551850226640883283553976433346871880)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = false)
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
    (b78 : f 78 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496746644948939442551850226640883283553976433346871880 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496746644948939442551850226640883283553976433346871880 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=97 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=135 ∨ z.val=153 ∨ z.val=155 ∨ z.val=157 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b15,b22,b23,b26,b29,b32,b48,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
    exact eq.mpr (j10.mpr trivial)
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
    exact eq.mpr (j13.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b15 b22 b23 b26 b29 b32 b48 b49 b51 b61 b64 b65 b67 b76 b77 b78 b86 b90 b102 b113 b125
