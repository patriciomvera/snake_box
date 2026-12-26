import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4211067) (leaf 46734412128261))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 4243765)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 466329117457) (leaf 66526426882121))) (.fork (.fork (leaf 4407807) (leaf 70926889590849)) (.fork (leaf 85214231748627) (leaf 16084282273381965851))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 123709890961621) (.fork (leaf 4506053) (leaf 52615184480))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 68727329300533) (leaf 4309325))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 470490374939) (leaf 97318524526761))) (.fork (.fork (leaf 4210995) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 54516201) (leaf 931005867666333557036501762136)) (.fork (leaf 831958574674898568059919335440) (leaf 72018749857795))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 51004375112))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 52232641437727)) (.fork (leaf 41206341687) (leaf 434381398715)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 57236277) (leaf 66526963769369))) (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 56318661) (leaf 4391265))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 689) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (leaf 475457037097) (.fork (leaf 54225993848) (leaf 135804115935383)))) (.fork (.fork (leaf 55794309) (.fork (leaf 43433863667727) (leaf 4407735))) (.fork (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630)) (.fork (leaf 66528440279127) (leaf 138005018599635))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 29 59 11 (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472101184289) (.fork (leaf 40133852209157) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 38118957065) (leaf 34636831121435)) (.fork (leaf 4538825) (leaf 120409073868827)))) (.fork (.fork (leaf 56728311) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 123709085524113)) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936))))) :=
  ⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 8 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 4391291) (leaf 124807926014083))) (.fork (.fork (leaf 452503003883) (leaf 123709890928797)) (.fork (leaf 53328528793625) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 467537224469) (.fork (leaf 53332287332377) (leaf 70926621089857))) (.fork (.fork (leaf 85218258280467) (leaf 67627146567755)) (.fork (leaf 460020114175) (leaf 4227425))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 141302345490649))) (.fork (.fork (leaf 54139323) (leaf 140204444672183)) (.fork (leaf 96211495673899) (leaf 113812943986823)))) (.fork (.fork (leaf 455724622579) (.fork (leaf 42817151055) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 107213323526147))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243787) (.fork (leaf 102815008776219) (leaf 28039358603267))) (.fork (leaf 4227393) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 55450203))) (.fork (.fork (leaf 42145980485) (leaf 767577832769376733023948816406)) (.fork (leaf 53330676293657) (leaf 822053845287203943693542834244))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057856721) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 4587983) (leaf 100616656707719)))) (.fork (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 96214717030447))) (.fork (.fork (leaf 70927023808577) (leaf 15976165094388424707)) (.fork (leaf 128108608430249) (leaf 70925010280529))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43756789853) (.fork (leaf 67624059232283) (leaf 4407775))) (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 4571523) (leaf 52228882915343)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 450892194535) (leaf 137996964618299)) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))))) :=
  ⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 139105067229307) (leaf 47832447049751))) (.fork (.fork (leaf 49796268086) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205)))) (.fork (.fork (leaf 40132468775) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 70926889525313)) (.fork (leaf 85216110829595) (leaf 15940131898786537499))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800))) (.fork (leaf 44964896879) (.fork (leaf 35738356211743) (leaf 44535523156041)))) (.fork (.fork (leaf 4440533) (.fork (leaf 48930482233353) (leaf 55614063))) (.fork (.fork (leaf 140202833862871) (leaf 53565813)) (.fork (leaf 57465681) (leaf 132503030849709))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67626206978075) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 792339658304644129070137147440) (leaf 4489697)))) (.fork (.fork (leaf 54663675) (.fork (leaf 123709085573265) (leaf 4276601))) (.fork (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)) (.fork (leaf 4243837) (leaf 51407077454))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 11 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 623) (leaf 92918464454791))) (.fork (.fork (leaf 53205321) (leaf 822053845287203943693542834188)) (.fork (leaf 141304224751841) (leaf 4210971)))) (.fork (.fork (leaf 4473321) (.fork (leaf 461496689413) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 444985893593)) (.fork (leaf 100617059377319) (leaf 58203051))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391295) (.fork (leaf 4276505) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 55528894341157)) (.fork (leaf 136905641205941) (leaf 57662313)))) (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 34636696870935))) (.fork (.fork (leaf 140203907735727) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 54430859288579))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127008828317795) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 70926889607261))) (.fork (.fork (leaf 50601672770) (leaf 99516339658901)) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 53330676293663) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 57105189) (leaf 131403384741935)) (.fork (leaf 66526426865689) (leaf 141304358969569)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 85218258542619) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 45636067449))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 113809185431687) (.fork (leaf 443643552467) (leaf 136905775308983))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4489725)))) (.fork (.fork (leaf 96214716899371) (.fork (leaf 4211071) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 127007083520135) (leaf 53823291506)) (.fork (leaf 1005271995260933923337441165334) (leaf 641))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 132503030833297) (leaf 99509359501333)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (.fork (leaf 464449839883) (leaf 29138736029701)) (.fork (leaf 4325697) (leaf 129207986053219))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901619) (.fork (leaf 4309329) (leaf 58384693))) (.fork (leaf 4588027) (.fork (leaf 1158785629363652716749034520660) (leaf 48929945346057)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 95117218521101) (leaf 437334549187))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 16516663028424859803) (leaf 105015642808479))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(endC h 25 true (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 58399683))) (.fork (.fork (leaf 70927023611969) (leaf 132506789388457)) (.fork (leaf 458543538941) (leaf 136901614297269)))) (.fork (.fork (leaf 655) (.fork (leaf 67623924883483) (leaf 4211023))) (.fork (.fork (leaf 473577759523) (leaf 99517816021045)) (.fork (leaf 583) (leaf 101716972740661))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4210975) (.fork (leaf 88521223397517) (leaf 56908557))) (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))) (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 4506001))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 4276533))) (.fork (.fork (leaf 121506572230797) (leaf 105015105871919)) (.fork (leaf 4432411) (leaf 70926889525345)))) (.fork (.fork (leaf 85214231748619) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (.fork (leaf 458812007165) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (leaf 31338296188937) (.fork (leaf 66527500755017) (leaf 52883652708)))) (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 35737953558581))) (.fork (.fork (leaf 123710025162959) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 56531679) (leaf 792339658304644129070137081888)) (.fork (leaf 4424161) (leaf 54532587)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)) (.fork (leaf 55401045) (leaf 4522421))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 615) (.fork (leaf 4309361) (leaf 66526426767385))) (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 124801482793059) (leaf 5014110)))) (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 53331750395977))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 141304358985975) (leaf 54494462076))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 123705863938193) (leaf 57645927)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))) (.fork (.fork (leaf 52229017165851) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 464718308107))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46732801122309) (.fork (leaf 54876693) (leaf 132505178546321))) (.fork (leaf 137997233119347) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)))) (.fork (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 57731273482279))) (.fork (.fork (leaf 55253571) (leaf 52822711)) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 6 (by decide)),(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 66526426865737) (leaf 123710025179351))) (.fork (.fork (leaf 70926620958785) (leaf 67627146567723)) (.fork (leaf 16408510665058967587) (leaf 56171187)))) (.fork (.fork (leaf 45501833335) (.fork (leaf 69823350956063) (leaf 443509318355))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 58006419)) (.fork (leaf 107211175518211) (leaf 4555181))))) :=
  ⟨⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 1084509830362490931464203714614) (leaf 53332690018385))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 140202833862815) (leaf 114912455172233)))) (.fork (.fork (leaf 4530727) (.fork (leaf 123705863954577) (leaf 53332555767885))) (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 16480616639220310139) (leaf 46843117578))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4588001) (leaf 4391289))) (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4358525) (leaf 18143619768329)))) (.fork (.fork (leaf 51944013910) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 110512261111943) (leaf 123709622509769)) (.fork (leaf 4342043) (leaf 16228362279233740827))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 461765157637) (leaf 124802288115811))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 445254361817) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 58383297) (.fork (leaf 70927023743073) (leaf 85214231765019))) (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(incC true 9 19 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 31 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 653) (.fork (leaf 67624193450011) (leaf 53942691))) (.fork (.fork (leaf 134705544077493) (leaf 861672762837928402911926845468)) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 56892171) (leaf 30238650343447))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 61029942616163)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 599) (leaf 911196409186092209084383756336)) (.fork (leaf 4424093) (leaf 4210991))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889394241) (.fork (leaf 85218258313243) (leaf 67627280851043))) (.fork (.fork (leaf 15935627749403353115) (leaf 132506789159081)) (.fork (leaf 56138415) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 671) (.fork (leaf 54122937) (leaf 53331750412365))) (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 139105067180253) (leaf 455590388467))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 123710025162911))) (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 470758843163)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503))) (.fork (.fork (leaf 16476099295160590435) (leaf 463241732871)) (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 132505178595473))) (.fork (.fork (leaf 4301323) (leaf 4268551)) (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 110510650499207)) (.fork (leaf 4391281) (leaf 57269049))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4243739) (leaf 56351433))) (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 96218744414255) (.fork (leaf 70927023808625) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 38655893521))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 10 (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 132507191861423) (leaf 48185458718))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 55024167)) (.fork (leaf 137997233119291) (leaf 140204578398331)))) (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (.fork (leaf 53002939) (leaf 4227441)) (.fork (leaf 88521357615255) (leaf 467805692693))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (leaf 1208304440598833875863278518376) (.fork (leaf 4342113) (leaf 681)))) (.fork (.fork (leaf 123709890961617) (.fork (leaf 96217938927759) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (leaf 55777923))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53746059) (.fork (leaf 69827109511255) (leaf 138005152948451))) (.fork (.fork (leaf 68725987057741) (leaf 4440451)) (.fork (leaf 4473289) (leaf 16223910910703919227)))) (.fork (.fork (leaf 56711925) (.fork (leaf 46732801155093) (leaf 4358465))) (.fork (.fork (leaf 133606032564323) (leaf 137997098901611)) (.fork (leaf 58384695) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 110512261177481) (leaf 4243789)) (.fork (leaf 1228113899115955196763739390064) (leaf 757673105447744466510940487698)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 56498907))) (.fork (.fork (leaf 140200551833775) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 70926889590897) (leaf 136904835899593)))) (.fork (.fork (leaf 55990941) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 442032743119)) (.fork (leaf 57826173) (leaf 39192829977))))) :=
  ⟨⟨⟨(monoC true 10 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651))) (.fork (leaf 466194883345) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 70925010083873) (leaf 1228113899115955198964373520496))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 23 47 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 13 26 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 4276531))) (.fork (.fork (leaf 136904298930389) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 102814874558491) (leaf 463107498759))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 4456929)) (.fork (leaf 72020360470531) (leaf 95119232573485))))) :=
  ⟨⟨⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 4243757) (leaf 51272843340))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 69825364353055) (leaf 41743278143)))) (.fork (.fork (leaf 53188935) (.fork (leaf 4334095) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 87421577519247) (leaf 57252663)) (.fork (leaf 141304224751857) (leaf 120406925860891))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 3 1 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 62127843418185) (leaf 125906229502117)))) (.fork (.fork (leaf 476665144109) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 29140078338053) (leaf 827006209981051255601953849358)) (.fork (leaf 139104933028021) (leaf 472235418401))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440499) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339)))) (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 58384719) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 452637237995) (leaf 134702322327605))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4972590) (.fork (leaf 911196409186092210184164016176) (leaf 4538781))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 70926084087873)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287))) (.fork (.fork (leaf 4292961) (leaf 679)) (.fork (leaf 96216999387271) (leaf 1143923699357457876775989264462))))) :=
  ⟨⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475188568873) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 118210990497927) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 42951385169) (.fork (leaf 66524816023605) (leaf 4555249))) (.fork (.fork (leaf 13745036271621) (leaf 4407683)) (.fork (leaf 16476112489837125755) (leaf 4489709))))) :=
  ⟨⟨⟨(incC true 29 59 9 (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56695539) (.fork (leaf 4292929) (leaf 54712833))) (.fork (.fork (leaf 137997233135739) (leaf 4555259)) (.fork (leaf 4391293) (leaf 92919001391241)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 53332555735117) (leaf 136904298930391))) (.fork (.fork (leaf 4374811) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 124801482776643))))) :=
  ⟨⟨⟨(monoC true 22 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455))) (.fork (leaf 7147429601283) (.fork (leaf 48934106603545) (leaf 70927023743041)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 43891023967))) (.fork (.fork (leaf 67623924949019) (leaf 95118293082253)) (.fork (leaf 441898509007) (leaf 57809787))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 3 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 39058595863) (.fork (leaf 762606125262424593148619816980) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 140203773255855) (leaf 88521223397525)) (.fork (leaf 466060649233) (leaf 47830836387863)))) (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))))) :=
  ⟨⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 4358523))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003)))) (.fork (.fork (leaf 55237185) (.fork (leaf 139103322218709) (leaf 35736342749209))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4440477)) (.fork (leaf 57072417) (leaf 131403384938543))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 14 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85216110796819) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 35738356146207)) (.fork (leaf 443375084243) (leaf 70926621139061)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5218508) (.fork (leaf 140202833862863) (leaf 4489713))) (.fork (leaf 97318390276241) (.fork (leaf 67626072694811) (leaf 1218209169838954549289179250796)))) (.fork (.fork (leaf 46574649350) (.fork (leaf 4440571) (leaf 4358445))) (.fork (.fork (leaf 42334217674757) (leaf 625)) (.fork (leaf 767577834835439091427274276902) (leaf 67627817787491))))) :=
  ⟨⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (.fork (leaf 4292891) (leaf 53332287299657)) (.fork (leaf 461630923525) (leaf 445120127705)))) (.fork (.fork (leaf 4538831) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (.fork (leaf 96211495673871) (leaf 457335431929)) (.fork (leaf 649) (leaf 139104664461493))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 7 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 861672762837914890463374573596) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 56875785) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 58384737) (leaf 138005018534011)) (.fork (leaf 68727732084829) (leaf 125908377215173))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 4440501) (leaf 35736342732825))) (.fork (.fork (leaf 53332287234073) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 86322064891931)))) (.fork (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 66524279119897) (leaf 53762445))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 69827109511223) (leaf 57629541))) (.fork (leaf 53332555702301) (.fork (leaf 4465183) (leaf 18144022454287)))) (.fork (.fork (leaf 4506057) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 132506252353737))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 18143619751945) (leaf 4473285)) (.fork (leaf 62129454243913) (leaf 633)))) (.fork (.fork (leaf 437468783299) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 57432909) (leaf 99517815234611)) (.fork (leaf 89619258433539) (leaf 51129505521691))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (.fork (leaf 132507057823917) (leaf 87421711769627)) (.fork (leaf 56515293) (leaf 54499815)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 7129) (leaf 53332287348761))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 70926889590881)) (.fork (leaf 136904835899561) (leaf 458677773053))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(monoC true 10 4 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 473711993635))) (.fork (.fork (leaf 4243805) (leaf 585)) (.fork (leaf 4227381) (leaf 109410601984131)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4211067) (leaf 46734412128261))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 4243765)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 466329117457) (leaf 66526426882121))) (.fork (.fork (leaf 4407807) (leaf 70926889590849)) (.fork (leaf 85214231748627) (leaf 16084282273381965851))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 123709890961621) (.fork (leaf 4506053) (leaf 52615184480))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 68727329300533) (leaf 4309325)))))) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 470490374939) (leaf 97318524526761))) (.fork (.fork (leaf 4210995) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 54516201) (leaf 931005867666333557036501762136)) (.fork (leaf 831958574674898568059919335440) (leaf 72018749857795))))) (.fork (.fork (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 51004375112))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 52232641437727)) (.fork (leaf 41206341687) (leaf 434381398715)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 57236277) (leaf 66526963769369))) (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 56318661) (leaf 4391265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (leaf 475457037097) (.fork (leaf 54225993848) (leaf 135804115935383)))) (.fork (.fork (leaf 55794309) (.fork (leaf 43433863667727) (leaf 4407735))) (.fork (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630)) (.fork (leaf 66528440279127) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 472101184289) (.fork (leaf 40133852209157) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 38118957065) (leaf 34636831121435)) (.fork (leaf 4538825) (leaf 120409073868827)))) (.fork (.fork (leaf 56728311) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 123709085524113)) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)))))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 4391291) (leaf 124807926014083))) (.fork (.fork (leaf 452503003883) (leaf 123709890928797)) (.fork (leaf 53328528793625) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 467537224469) (.fork (leaf 53332287332377) (leaf 70926621089857))) (.fork (.fork (leaf 85218258280467) (leaf 67627146567755)) (.fork (leaf 460020114175) (leaf 4227425))))) (.fork (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 141302345490649))) (.fork (.fork (leaf 54139323) (leaf 140204444672183)) (.fork (leaf 96211495673899) (leaf 113812943986823)))) (.fork (.fork (leaf 455724622579) (.fork (leaf 42817151055) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 107213323526147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243787) (.fork (leaf 102815008776219) (leaf 28039358603267))) (.fork (leaf 4227393) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 55450203))) (.fork (.fork (leaf 42145980485) (leaf 767577832769376733023948816406)) (.fork (leaf 53330676293657) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 132507057856721) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 4587983) (leaf 100616656707719)))) (.fork (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 96214717030447))) (.fork (.fork (leaf 70927023808577) (leaf 15976165094388424707)) (.fork (leaf 128108608430249) (leaf 70925010280529)))))) (.fork (.fork (.fork (.fork (leaf 43756789853) (.fork (leaf 67624059232283) (leaf 4407775))) (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 4571523) (leaf 52228882915343)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 450892194535) (leaf 137996964618299)) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 139105067229307) (leaf 47832447049751))) (.fork (.fork (leaf 49796268086) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205)))) (.fork (.fork (leaf 40132468775) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 70926889525313)) (.fork (leaf 85216110829595) (leaf 15940131898786537499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800))) (.fork (leaf 44964896879) (.fork (leaf 35738356211743) (leaf 44535523156041)))) (.fork (.fork (leaf 4440533) (.fork (leaf 48930482233353) (leaf 55614063))) (.fork (.fork (leaf 140202833862871) (leaf 53565813)) (.fork (leaf 57465681) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 67626206978075) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 792339658304644129070137147440) (leaf 4489697)))) (.fork (.fork (leaf 54663675) (.fork (leaf 123709085573265) (leaf 4276601))) (.fork (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)) (.fork (leaf 4243837) (leaf 51407077454)))))) (.fork (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 623) (leaf 92918464454791))) (.fork (.fork (leaf 53205321) (leaf 822053845287203943693542834188)) (.fork (leaf 141304224751841) (leaf 4210971)))) (.fork (.fork (leaf 4473321) (.fork (leaf 461496689413) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 444985893593)) (.fork (leaf 100617059377319) (leaf 58203051))))) (.fork (.fork (.fork (leaf 4391295) (.fork (leaf 4276505) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 55528894341157)) (.fork (leaf 136905641205941) (leaf 57662313)))) (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 34636696870935))) (.fork (.fork (leaf 140203907735727) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 54430859288579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828317795) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 70926889607261))) (.fork (.fork (leaf 50601672770) (leaf 99516339658901)) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415))))) (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 53330676293663) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 57105189) (leaf 131403384741935)) (.fork (leaf 66526426865689) (leaf 141304358969569)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 85218258542619) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 45636067449)))))) (.fork (.fork (.fork (.fork (leaf 113809185431687) (.fork (leaf 443643552467) (leaf 136905775308983))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4489725)))) (.fork (.fork (leaf 96214716899371) (.fork (leaf 4211071) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 127007083520135) (leaf 53823291506)) (.fork (leaf 1005271995260933923337441165334) (leaf 641))))) (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 132503030833297) (leaf 99509359501333)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (.fork (leaf 464449839883) (leaf 29138736029701)) (.fork (leaf 4325697) (leaf 129207986053219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997098901619) (.fork (leaf 4309329) (leaf 58384693))) (.fork (leaf 4588027) (.fork (leaf 1158785629363652716749034520660) (leaf 48929945346057)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 95117218521101) (leaf 437334549187))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 16516663028424859803) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 58399683))) (.fork (.fork (leaf 70927023611969) (leaf 132506789388457)) (.fork (leaf 458543538941) (leaf 136901614297269)))) (.fork (.fork (leaf 655) (.fork (leaf 67623924883483) (leaf 4211023))) (.fork (.fork (leaf 473577759523) (leaf 99517816021045)) (.fork (leaf 583) (leaf 101716972740661)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (.fork (leaf 88521223397517) (leaf 56908557))) (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))) (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 4506001))))) (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 4276533))) (.fork (.fork (leaf 121506572230797) (leaf 105015105871919)) (.fork (leaf 4432411) (leaf 70926889525345)))) (.fork (.fork (leaf 85214231748619) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (.fork (leaf 458812007165) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (leaf 31338296188937) (.fork (leaf 66527500755017) (leaf 52883652708)))) (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 35737953558581))) (.fork (.fork (leaf 123710025162959) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))))) (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 56531679) (leaf 792339658304644129070137081888)) (.fork (leaf 4424161) (leaf 54532587)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)) (.fork (leaf 55401045) (leaf 4522421)))))) (.fork (.fork (.fork (.fork (leaf 615) (.fork (leaf 4309361) (leaf 66526426767385))) (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 124801482793059) (leaf 5014110)))) (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 53331750395977))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 141304358985975) (leaf 54494462076))))) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 123705863938193) (leaf 57645927)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))) (.fork (.fork (leaf 52229017165851) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 464718308107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (.fork (leaf 54876693) (leaf 132505178546321))) (.fork (leaf 137997233119347) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)))) (.fork (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 57731273482279))) (.fork (.fork (leaf 55253571) (leaf 52822711)) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))))) (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 66526426865737) (leaf 123710025179351))) (.fork (.fork (leaf 70926620958785) (leaf 67627146567723)) (.fork (leaf 16408510665058967587) (leaf 56171187)))) (.fork (.fork (leaf 45501833335) (.fork (leaf 69823350956063) (leaf 443509318355))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 58006419)) (.fork (leaf 107211175518211) (leaf 4555181)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 1084509830362490931464203714614) (leaf 53332690018385))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 140202833862815) (leaf 114912455172233)))) (.fork (.fork (leaf 4530727) (.fork (leaf 123705863954577) (leaf 53332555767885))) (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 16480616639220310139) (leaf 46843117578))))) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4588001) (leaf 4391289))) (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4358525) (leaf 18143619768329)))) (.fork (.fork (leaf 51944013910) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 110512261111943) (leaf 123709622509769)) (.fork (leaf 4342043) (leaf 16228362279233740827)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 461765157637) (leaf 124802288115811))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 445254361817) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 58383297) (.fork (leaf 70927023743073) (leaf 85214231765019))) (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 653) (.fork (leaf 67624193450011) (leaf 53942691))) (.fork (.fork (leaf 134705544077493) (leaf 861672762837928402911926845468)) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 56892171) (leaf 30238650343447))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 61029942616163)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 599) (leaf 911196409186092209084383756336)) (.fork (leaf 4424093) (leaf 4210991))))) (.fork (.fork (.fork (leaf 70926889394241) (.fork (leaf 85218258313243) (leaf 67627280851043))) (.fork (.fork (leaf 15935627749403353115) (leaf 132506789159081)) (.fork (leaf 56138415) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 671) (.fork (leaf 54122937) (leaf 53331750412365))) (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 139105067180253) (leaf 455590388467))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 123710025162911))) (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 470758843163)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503))) (.fork (.fork (leaf 16476099295160590435) (leaf 463241732871)) (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552))))) (.fork (.fork (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 132505178595473))) (.fork (.fork (leaf 4301323) (leaf 4268551)) (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 110510650499207)) (.fork (leaf 4391281) (leaf 57269049)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4243739) (leaf 56351433))) (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 96218744414255) (.fork (leaf 70927023808625) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 38655893521))))) (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 132507191861423) (leaf 48185458718))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 55024167)) (.fork (leaf 137997233119291) (leaf 140204578398331)))) (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (.fork (leaf 53002939) (leaf 4227441)) (.fork (leaf 88521357615255) (leaf 467805692693)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (leaf 1208304440598833875863278518376) (.fork (leaf 4342113) (leaf 681)))) (.fork (.fork (leaf 123709890961617) (.fork (leaf 96217938927759) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (leaf 55777923))))) (.fork (.fork (.fork (leaf 53746059) (.fork (leaf 69827109511255) (leaf 138005152948451))) (.fork (.fork (leaf 68725987057741) (leaf 4440451)) (.fork (leaf 4473289) (leaf 16223910910703919227)))) (.fork (.fork (leaf 56711925) (.fork (leaf 46732801155093) (leaf 4358465))) (.fork (.fork (leaf 133606032564323) (leaf 137997098901611)) (.fork (leaf 58384695) (leaf 1158778375661147563935220793428)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 110512261177481) (leaf 4243789)) (.fork (leaf 1228113899115955196763739390064) (leaf 757673105447744466510940487698)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 56498907))) (.fork (.fork (leaf 140200551833775) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 70926889590897) (leaf 136904835899593)))) (.fork (.fork (leaf 55990941) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 442032743119)) (.fork (leaf 57826173) (leaf 39192829977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651))) (.fork (leaf 466194883345) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 70925010083873) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 4276531))) (.fork (.fork (leaf 136904298930389) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 102814874558491) (leaf 463107498759))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 4456929)) (.fork (leaf 72020360470531) (leaf 95119232573485)))))) (.fork (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 4243757) (leaf 51272843340))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 69825364353055) (leaf 41743278143)))) (.fork (.fork (leaf 53188935) (.fork (leaf 4334095) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 87421577519247) (leaf 57252663)) (.fork (leaf 141304224751857) (leaf 120406925860891))))) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 62127843418185) (leaf 125906229502117)))) (.fork (.fork (leaf 476665144109) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 29140078338053) (leaf 827006209981051255601953849358)) (.fork (leaf 139104933028021) (leaf 472235418401))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440499) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339)))) (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 58384719) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 452637237995) (leaf 134702322327605))))) (.fork (.fork (.fork (leaf 4972590) (.fork (leaf 911196409186092210184164016176) (leaf 4538781))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 70926084087873)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287))) (.fork (.fork (leaf 4292961) (leaf 679)) (.fork (leaf 96216999387271) (leaf 1143923699357457876775989264462)))))) (.fork (.fork (.fork (.fork (leaf 475188568873) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 118210990497927) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 42951385169) (.fork (leaf 66524816023605) (leaf 4555249))) (.fork (.fork (leaf 13745036271621) (leaf 4407683)) (.fork (leaf 16476112489837125755) (leaf 4489709))))) (.fork (.fork (.fork (leaf 56695539) (.fork (leaf 4292929) (leaf 54712833))) (.fork (.fork (leaf 137997233135739) (leaf 4555259)) (.fork (leaf 4391293) (leaf 92919001391241)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 53332555735117) (leaf 136904298930391))) (.fork (.fork (leaf 4374811) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 124801482776643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455))) (.fork (leaf 7147429601283) (.fork (leaf 48934106603545) (leaf 70927023743041)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 43891023967))) (.fork (.fork (leaf 67623924949019) (leaf 95118293082253)) (.fork (leaf 441898509007) (leaf 57809787))))) (.fork (.fork (.fork (leaf 39058595863) (.fork (leaf 762606125262424593148619816980) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 140203773255855) (leaf 88521223397525)) (.fork (leaf 466060649233) (leaf 47830836387863)))) (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))))) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 4358523))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003)))) (.fork (.fork (leaf 55237185) (.fork (leaf 139103322218709) (leaf 35736342749209))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4440477)) (.fork (leaf 57072417) (leaf 131403384938543))))) (.fork (.fork (.fork (leaf 85216110796819) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 35738356146207)) (.fork (leaf 443375084243) (leaf 70926621139061)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 5218508) (.fork (leaf 140202833862863) (leaf 4489713))) (.fork (leaf 97318390276241) (.fork (leaf 67626072694811) (leaf 1218209169838954549289179250796)))) (.fork (.fork (leaf 46574649350) (.fork (leaf 4440571) (leaf 4358445))) (.fork (.fork (leaf 42334217674757) (leaf 625)) (.fork (leaf 767577834835439091427274276902) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (.fork (leaf 4292891) (leaf 53332287299657)) (.fork (leaf 461630923525) (leaf 445120127705)))) (.fork (.fork (leaf 4538831) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (.fork (leaf 96211495673871) (leaf 457335431929)) (.fork (leaf 649) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 861672762837914890463374573596) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 56875785) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 58384737) (leaf 138005018534011)) (.fork (leaf 68727732084829) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 4440501) (leaf 35736342732825))) (.fork (.fork (leaf 53332287234073) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 86322064891931)))) (.fork (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 66524279119897) (leaf 53762445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 69827109511223) (leaf 57629541))) (.fork (leaf 53332555702301) (.fork (leaf 4465183) (leaf 18144022454287)))) (.fork (.fork (leaf 4506057) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 18143619751945) (leaf 4473285)) (.fork (leaf 62129454243913) (leaf 633)))) (.fork (.fork (leaf 437468783299) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 57432909) (leaf 99517815234611)) (.fork (leaf 89619258433539) (leaf 51129505521691)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (.fork (leaf 132507057823917) (leaf 87421711769627)) (.fork (leaf 56515293) (leaf 54499815)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 7129) (leaf 53332287348761))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 70926889590881)) (.fork (leaf 136904835899561) (leaf 458677773053))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 473711993635))) (.fork (.fork (leaf 4243805) (leaf 585)) (.fork (leaf 4227381) (leaf 109410601984131)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,105960926560810311716909,35850991769330638409583413098076627724767287,64095750325580225478420028559424,3961659608259595000986059673666,2406369449143321308242870538851336695072803688386636,127596536630518583379,116292382422731106390100,8451416384296620163979120727,8451416384296690532723298393,559878120757257931113495510918467705,35851022341574541462648489885639014172692607,127596536630519107728,8212023098997335974059544722,3822993396831870252159535779987,4476666848432160529054060122260,4476647504438383016675815592085,36775956630,38386765975,38923702424,40534511769,41071448218,43219194011,44830003356,49125494941,51273240734,51810177183,52884050080,53957922977,54494859426,55568732323,56105668772,57179541669,58253414566,59327287463,59864223912,60401160361,62548906154,64159715499,64696651948,66307461293,66844397742,68992143535,170744811696,65205646988452136111023738425521,1901354979507,1907260625076,8451390126077147916300030152,127989809984170758346,70363060031578063471875343061204,15624128417435876,15575371702440165,1038482444534174224814312,8451416384314775299976958222,303476245283290184458277173,64095780549316011654508101865782,1761687081281,122688147779,146312696132,170726461765,150605435206,145238757703,124298760520,93546141322454630607524528180994954336668687929676,147384996173,64095819234942239322641692463438,162678575439,281811264703101614960239757234191733072,114098213202,121467608145554379097,117432083801528930654,281815159004974887521045105129060307296,121503834853592469861,244597424051107799771622916636940865895,252573684006177816238196290913606439272,2406369449143321308242870538846614328589934043173226,2463393257453686276634738253743403428036781065474421,8153984033592630577723019640,8560440773122258826367439229,567244319581955947308330195986780564,106551312390378294972821,281815158975264327168581929053797486998,148461097367,146850484632,150606221721,1840079802778,36957883831869559687298856538375802176246198,959924146214113622600290744,35966589411049720985201882223980811816899001,36445706983674402341758313671244741458629053,36565486376830572680897421533060723869061566,3644632100508856551023087980991,15324652449206723,1797660381638,1803565961671,15320253865824712,1031704150026294503215563,145237709263,1798198038993,1798735696343,311057201673539447808240220712296157657,148997968346,126769088193474859484,567164715057864448183450861143331295,1846523040224,1852427899362,121503641340619854307,1834710438372,15478992077165031,1028742545615871454319082,1025495918658898573234667,1022249291701925692150252,15223485031092717,14682453367886319,281811021314183953288591506789509632496,121467801659600867825,15474204284391922,15421421283807731,15623744308810230,125940452402005905912,148459786745,123125328636371276282,15131114779873787,69235813989854400959545846600189,119089606531404501502,126764729727234609663]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 109133129986019086871545875566132125374288283833227463743183854719811644298115088371644781313726901404562335906887356256145653260556097293171012829561114143280762156339895311184720348024674503189350561417187051784795154647640291224002521315606066912878354535368943111543244922205083814290857575320409826658573206544282158182002985996646676589126363982761239269739598228822898072232270003712003145447551217512127947282151076232779855928162694819227469517751095617776735783991325353912226023026957380058547152687046529859289918053301076534275667972452356926044450366586205730892769202088028558785888591218919550397928425881596707612246952982205943676470728702367459911871286050326003994721259549084025831860234107369336772992866107407255571013720335975349158952169068379919967495739023839816035195448052852717948094312252221259438719715558661483254845063110914098542378936607649017656390849397592825708838266631891668268307611309470552703924173227094437047053197391878703532130475887224743870233993114772479726565174767404049772704866631170710437467889041998105512732438487894814820059557739526156469955953158269673450500911859337404643079487892950809885670684860802189545250047340611580527034183938198839832478674380188073606442055022439729601099059684349969730593717698619798545905877315857145241593004178616922568869797750336251752629279847123546675479420569650759685667231691247677042593804038352795033047535436671722588438307787448373172161517573479796854344512340684704632922292505131106056576197000907589330595828162234733453512422155862866783344300057836041729562305657601107816644472216209314009365040454942970686930914803809848002348503708955122733091540617808302910449938038194363312151617411546032288625325886156546069049524810491370188702022448525337630219226365134241713946113353978084470154801413424943395963171232772091450062087445984419827213454463933876005995616914403872119231988504317723808588463418760538505794510834272122321871341114872606878125975343162693967990438187778089246335261736173237208175913526947072313621363906612956485450189305806137360495284601046275944116202801193803958463445144742936253975172523873577771748665564673576841533182555591085379658302916843827552442166076532753669283242434827646734082766476893370915822834273043994765433955655824228607027684862524364840091557561950103104055912442419186814884010665190675684833652360656337385300158953450914656593414699277324903025834384784113631849325887858899739126832592236677556907371722947703508988581344163686797425362566328037418383767818873809735692995652379538387086355900940578483731352044400290032111642374954168100886618092033654271357117054508617605202214950122962409630307852386429571805323843686592952936463212654931781175629458514350479500408731108505730352026790565127699551273329475605892356910086364980810681250035485810034826050271469168448006585409582048477224520472111465139238923796490151062548678271995895333395379990852511878716758468108294489661879366728731364122700581710955425644282570775441465849362313822395367898685828236517092119629726627388968222864857679239314946231781146671940837891151077630119050631307507053564196149554771701540505463657703698616569391081618366068641486009787213924739689415820449457775356742723316693139125156860723249811181519563286835356656011434181004058046775546991217834)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4721985020816235739213540194724495856137,3268289863133344097525284803082,70581075010332554258768285504014,567179788214572678761046820105851418,147386044955,122688934429,15025548778312224,148458738214,311059716959742275538589418610991174186,122296565148254540332,127161046494980149816,1051739115552189626389049,129132433980,8398524109233535368553402941,8345329897430965788102201918,295711850490400802892152438136455230352657584703,126372767029025149504,8371927150906203168004215361,128386126751916298838,8451413137669663191098036825,1041729071504341245629023,121503834854666343009,126764681347112178274,123918058929422537316,8451413137669733559842214501,127161042247548441190,3367337155829698736964179202663,68800059097207241285037682954857,303082807363423605350829432214898610803,285804384960600707011213509683399037557,69235813985132034476676201386615,20402606715,8533844405090736984523903612,1870148244093,41945271053836209382297112546185855,15122317612913280,2341312181351504846707599446925935919960709,70581075010332608579074835452553,225985960004830868458990729612585734795,15623750214062734,145237971606,14981562944295575,120674974606304744089,69235813991036703948119510979230,303082726124846467286565897874597745311,4736615763168766612058005986942802563745,4391827956366868537898994395501104829092,135576195751,69235815202176403069772645077674,69235818830280045900932190638765,549169008486529847832570688017601208,147387617977,43893531317140859200334999466349243,15623756119839422,4736713942984869075854294350433337348799,54762345152,82949852973047826185738552011429001487106198213314,76006292801014731719675900597689718104484476097221,25962128096455789640779783696323274,76006292801014731719675900597247140372899712733900,334986226591506927531424716490396046030,281811021314183953288591506791925551823,82949496030439603338681261477730124660962980270804,148457951957,127596536656289436381,249914985150582943811691784691282252511,127596536630517535460,1822360900328,1038482426519775446143723,7962950732034438240679072496,1798197318389,314843287451682364179987028236702886542369755904,576495316749756603471949587488772886,4646336825053666954309271387596708221719,1845984662317,1038482372476579113145134,1845986104111,20179921358465786304475006929977178166593191986935730995,1857798705972,3070233959825051595828613550904,42269611266746657269405941041075002,44136821175417624548523131210404667,1031663868564554741027644,244597423456874819511891398246761239358,1031694024579704590013249,133425566530,2463394331079944608313609844536031416303663672562499,300614932836962703964565171835992967791050330954,36843219267795362675362925625846748806222682,99063206747,30506011840789485154589468643824478,212692057483966287548131021742082003809,3070233959825051595828614075234,8451637450077511537241461606,14836409692427111,200236474558579816371931846038268112725506325451629,67237149145333539506497916461064902861678645089136,69927251863552292394157164565362,67237149145334869059041965596307346540899144569716,294727710329122482975693035459812805418795766689,126335402425901578795333677116175414871771062465428079325030373438935517613581476753937369,528804914549391173715474213238838237,4991683760158820886944415486942,8507248037779784481425691619,300704310042328689977624607956882566302398518244,128386078372599272427,302702535213174372395328190275621411772730282992,106551312390378294973425,2479739126946432506395542744078450614930630047273983]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1702203522363080638047585439065216528474201243616023604773514406406794767508665522140326039427190156729691819853030429590880787875448803815783600328491921967949377749712458277298347017025807254541356380479179364500452905949459049597003558507279307711927879986041061055860403658699110080099712351034041797090826359669108664182340981008766631960928593809800916222368447949345392758894141570687842217535086135042696583072025563305348962194059162406511994693346922884033342319261946317163875876198237525470995070781140189024039830597040427318830649135992541140334687010384499546333763357086313508688869427270055506466649901831725058060203922234997801613202360357186602584197796202141017188873876795045928766097060368370445251088259495377370010026927016010753000507802850524511080505794034391809644475497423177195219215573875978437339093946525299297465215337817980409042989689803844222046343470362742620410102521782681884394874167347105531549530761973249337571294151597745283306408826019590996590128036514579217750812868226515275691544547635693974370545755931091522148324581415545053824096104536684399804283849949808922331226107590301265407822849647011271622394613335914070907172956620445801599362899276661283196339450546115389108180671652330405950130447492456863454507558730963094815249985610659144518107739329808922533389124935674929028691660239851352854345642840909312916018377228628082013777657733496683189041942084732867735445966704548956834393842853410588463984088511204171665812079902217046964724602140986945457728109684702029941105221307812329507472165137516413536192669836611067741557268933659367899331954821011209711773315589712270916453218469523284872841097877895690381687565490613790075025744161354597105359959125041507790671288342660325953325082157454943956040907351108299956868184899519522815340401594734604265410528736030379521077052634068475438987379278115208460668072791587774783345606105242991504201049688307170246901800319718444546148739131478634459154764172231198753069569132057544143156844416321419589216192804621969534741494705601736308924327590181944498011475157013394396232992380170378341121959647086768762354009417062039583820641878041428394197563163677078563675673066627099720046503168566223356983557468746454343420770887262075281090842545426849550489043601585938186758899983493894189720941295722297049148741251218062292628123246788017723939713366244077634577788537227499549552226094137246200506912333772635822061715058110112839252222789939988405632580287461816593943636251295773313343170882276512321786416522420136219754673834635432843630259039244479864781490948458484452671938346405186385179164817453032132246218913008148580374266457576358154907705262283391753128787278431921413127909259767207048354771036836331233706934610029916729835403417713114813647017722895397011829434481141591531453795293758284715122440780580823976425762856317507755293678275951945268390222640271774266622771421634003051213542967790510620372954057385012204043076409853902625556965358778637177175096319755768494773490718595239353711649051745427936931456209831235219206720351085344918937642422559083571045660685801096393873390556382702270324024191663284348436849432038903127912763499800371474151768585661522715588847504165184516570248222865670119688891944435613129784099296412597103333524573730735027834244153641080873291610)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37572784662473795348920734756678379382871063,36843219267795303283255259598344668337509401,45602163933087843365185315525148979757151055607557147077121066,124314375698778887213,1047161335086339453456367938964856397441831341153367444798220885525304410738894429426135700527,3169205088571114717585278276657,559878120757249813249022404493907002,2308597880853466532602515460541891543831612,4338039321449963725856814863421,4337971620718603565688125330494,2415140153834836831995979188907867388288040750388290,2415140153834836831995979188903587743662940134413383,274454940333379726998606926,123918058931033347158,4912455596463784758257938601047,303467979844908465599124572,69235813991036703948121926898781,165314110323649682896055728044898013427398344293158729389150,8451637449356935600889205855,34400759434139228051697736707478624,29857420400348812579478538015904865,27585869709377320450984302746440804,30506536735829361033118351235912805,40891873363221060489675868710016103,37970849813664483375029323816408168,37971156855437289494456716139041897,36997413008230420575052420924675178,38433018487753313394195782588405443281425515,25962752096817538778953089885312108,25962742118342495460176383590798445,3961659608259324778411347678319,4516285764802221305012859180144,3307908780684086572792720856178,3644650234838908665829292250229,3486193907448908483640414966902,3486193907448872446047302980727,3644650234838872628229737813112,3644650234838908665822849799289,3307908780684086572791647114362,3723878398533908756916214699131,3486193907448908483642562450556,3486156430305742534773857850494,2773092081736095763897082582143,3486193907448908474844321944704,4991683760158784831759117456513,3070166259093691435659924542594,3723878398533908756920509666436,4516285765982939033117445461125,4516285765982939033117443495046,4516266421989107470946063881351,4516285765982812925730270483592,4753999269073784576075503768713,4753999269073820604872522732682,4753999269073820613670763238539,4991675297235325671585865274508,3723878398533872701730916668557,4338039321449963725853593113742,3327718239459457803827758503055,4833217762395335503453114078352,3961620920271913868842934473874,3961659608259595000986596545683,3961659608259595000986596676756,4575694797429831507103957062805,4575714140242945341170752361622,4753999269073820613668615754903,4912455596463820795857493038232,4912455596463820787054957565081,4912455596463820795857494086810,4912455596463820795851050587291,27585315112239720600590357585597597,27585275498158020602459598824805534,10125714474249002219938788087332641783094023327,24442929023264137740714336674593275479185659040,8451637450077511537240413348,1810011362470,1810548298919,1834173502632,1869611308201,1881960846506,1894310384811,44785977091124784314196519618745516,45434994447018386152554990564086957,45435113311025921607346067968169134,44461557650050641426996599906440367,42999599746691952033254819246707888,42512821916204311943080085215843505,578212002633638396551788109022762162,578212081861802091551879200240178355,41864042302837318861018087232771252,43486734183713736334517103643923637,38803245693227757678421519636638503999542454,2918428407213271075427887035313955492238519,356253467677403672176368504069425140920,146312172729,5397653126802873961831221793979,44217990394058842542234905365320893,44218069622222537542325996582737087,44218168734806821381909232891008193,139865724098,139865789635,139866313924,2836760639152245844196677129530331121489094,42269433000960491897992718200411336,42269690494910352269497032258491594,42269789607494636109080268566762700,138791064781,138791326926,138792113359,41944914447302065171209562179835089,343618012935360884847644034714212701395,343625801717446971383782336996761867477,145236923606,145239282903,359576944572955039761373216648038552793,5556109451831402637018309694683,142549751004,2891205817859595998350817066719414035322078,43080907650892724086363831092516064,43081085991640702926038158618203362,144160363747,43567507215594198805125342282716389,147385914598,147387094247,148459656424,45029286778204909359192795416761578,45029346254945352744076045538366700,45029465118952888198867122942448878,140937827567,140940973296,42594209048568778996280188279067890,142013273331,142014452980,142013404405,125503519517135869175,125539552712201344249,126296249811261003003,126332283006326478076,69235813992955435547764557419775,2496253717714153929262515112482722283746225859695873,2496253896120115517507500244769058760743476613190915,123125328637445149957,167569803097213900225461898821274963940046779829114135221513,36962998660951939142250800645802330245305612,124314472455802131725,558093268712135992523297119877666063,127989809983096886544,8615846824533484254498002193,8589250456465924819005478164,119053577582696928534,123125280256248845592,36843219267795729181776880734129774940722460,36843219267795768795858137866298572786439456,2512330503333736243730233344072106112458317247911202,554523564621893003380777224298435876,2512330770942678626097711042501610827954193378153766,2528407556562260940565429274090994656666284766369064,124710789224084608297,125539504332078912811,4586521565243464228630873813984763254062,169727598728043273020337082385267036753383204597906198861106,125503519518209742131,125539552713275217204,4601143073207005451210001295472451392823,4586521565253371375722615702271308928314,8424816474508384708024341821,127125013299914675519,127989761602974455104,8533633080181671171888518466,121467801658526995780,119053577583770801478,35977481770104569393566212642177212240467271,7991968198422224904444122441,2446561234797210524083708769879676845099918125274444,120711007801370219855,543652193074331871110774166021543249,165313915777686195891564172204755432058158401446571591963987,36472992052585609469737219363277668569781591,2967424424514961720574726897470906058249562,2989202495997901782236382872346539223782749,3010980567480841843898038847222172389315936,4476666850645913948481252332898,4476665639506340921022762554724,281815159004980933183323050765439997285,281815159004980933183323050757386933606,2308629782568803804637782431802339120911719,281811264752620426047860531181550572904,25962128096456232452716146101065066,25962752021863695240988312292726124,25962752021863695186934120842270062,25962752021862809743218582783792496,25962752021863695240988311486993778,28234342353513698030934110197618036,28234342353514140914939057998239094,26773998937976510772478590708946295,38782482959815115313539482408293753,4021087981043735693349764666746,366884777219143264779677210175932831100,368214005214928180652581017236213175678,358909409244433769542254367814250763648,2983763296256173720537629672996855076001154,366887698529965036138594132706239288708,364229242538395204392786518585678599558,362232479233896059224513885464951625097,362234994638955640049776236956856423820,362235400544717830583430807995258082703,2814936044283696096257799260093623957001618,2858492187249576219581111209844890288067989,4516284557057119418480484128151,29856826167367814509814035403675033,212681753306747125441132805437084669340,1132580026283603082657536178681931587917214,9278111914186125189591546844328878103845934495,82949496030437609496687584103920768950372559754656,766329989713548333936840934858711699087869982572123553,8615847119627069160855279010,1051739150345100409542052,2415140153834836831995979188912589754770910395602341,220668399459952862018772237913366631847,4331967263840183227663566664586030585259,536331906920241960295551676934100396,568964610567270069346503597970462127,69909253375505328485190044751282,8533844406189608695457748404,576495772311708179106422151288788405,69691375927705657841269740213686,4660958333155991651464060905344822941111,1363652269184005552334472624812830332476367926582910998359938493,294727503436113436803339971497052674157573150147,28558850972219444088855929193076167,304843548426009376578155783296463273353378895306,4542522854356996415675414636410017584589,1051738321682768973370837,69451851455214804730135746549208,8615833542823685997053449698,38802234160703069720050854289918312078743013,314843668570594936916512836485870082025596556780,568949567110239497726448377653204461,1372490428427429998849953416320706726790240043048716358954096110,169678657646323991205780742360472888900842890049443739047412,8478009210553279853588747767,2554350861391875654152300898329884454935702467024381,565379863012743101186143503030162942,567164715057864448183450861143332351]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 141775406385887282592801476293825055350172175952563675558413895825990748655645518924790755186121753316275243443030454964933984143589631302852423231687664636334617333416778432321001998989331349368348396835023552909317144040051593632435541403786848735197951903256120851453720207666629184944880951499438207138963135281038324028519330518106371724246857183106589296876483966565739283020816728720612716128877434190055097902091231145608395269556496549954409391806307682507040748865503865051022260928483824616233734034107059163580183131541029278632460910354625962438678781085925720644971971489955402871843458811702656861298122913184451550912098624930963531399095125261024575363970559329142467322982757674338442154982164529275552707951149056585363393987921724431400353513719551806205938505137870980711529677052058877084907607836337811215314007416930427414742410448030286829442303946986783252373981046327948425728362731391141475624167518895533172447314415836329267633440456394406809585000146878453660342128408637404885268924159444856275488243910410930407467414589734362812062041480155345668610546542764268444541439163516174414685920268120704901401189539267441997814561356991063719646016151370424662084432151999796656294621856169247291302491368524885813951330431596735360157332039469389435104196334565701946141216378031886238647588416993298025436057389396618207634137357191236065676245769034525864880454073052092342864807239034922498845367228292612356557520471068181240791258889159698794260443560298034590873833081969851466085835918213152576116405919682829582575182530607655922964564357478845192485182631641411157767865996103463298821567446966588330805344104061261208109358926995026246182647117798912475324021864454962642811544760561019979048906314272152417667896690056562530321753632721271290009438659323453848973939900065039393004554680240908729613553734767138371086831404456881131846347063053819297107529264833773165747245206569093263195484190523088676628197943071804223750754732810927056151420466493867370393755438051634341358295295191642809660149389338446634929976840196136284586232033801956244538876787573415275746277924795029732235098275283391203813367944275070491832951275808652789803510449473921642664747574194243735594401100378033421591967363344189026158443171859824692846443337773772989075700675250703221510195505832616453182105767973119713486910914101949402160185990010538236449097567078196772022153493707122409212505625090265233252187378941624426422160781857629559230352974330639022546861170606650427053751147303297167590059007760154373910957464546833167375594063873556079604197707793779423189425121710272874593811170034828190652592094157367906495766017263176833087407236802248384166649568848132638363232644816245479033209531732260138524715702330195747998961372113710061585353335783283770609807944339618589617049544156460468563371552896125300503303485809690192648433444069613401263195413700926744891526893593996480544699283678659365372223715744678490172614148386953385853572626292941412597466284793056089973619388991194014871917569252644957514723026419954542880250817520307242618395238663745129090843777636685410993387321612561210795006940990720794026380728868632474712227734842015271016095016636750892764522782039788016187933042156077322711109744567102707391785576648993422359941766129700260853913570598100929963098236959330133203862236803071246099531201447850476756853211157363050194604702541344211929152712234420393955934159964128230491461216940104319964437269049039006790064569415741245180186427159574128891519685688915096217774202832075632707417308373289268695301397135640981847946474855491957874925708894217833588978467982665645204027193925872433167546253048643514589113912401278756755768454366504224586097425930788495814002573954527398302727371466756114682420903049363385024663488)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [567164715056655078543100153860986368,528804597636741116658123839063037441,8151553195445514046972728835,4601143073207005451210001302069521159684,4601143073197098295116248308012542858757,6221138639887897200126367328493619162786655924618110787110633687326200304866825,8615847119681389467405227532,93547479535966537291890929591956359349139234723342,68344497162750221343874805241361,20179914781708418315411874983596610889367026934409696787,29856974733472189069246165476152853,308643168439996545643658259551611299147628516886,281816538179116166556351096657953429016,2308641084900990620323822835560223750755865,8534839054684247048303482399,1051739150345100408493601,4736713131391332170481079675160967386658,36711272116292291327267335252883876366882343,787000404182982518019483547984445085672905157432093933262156094781280851503,346273872907291947653019630327359215153,28558900526089675608296515823441458,8533626586927744031986619955,572681986059797748611834502734255671,572681550304903623136531133438465596,786912895347238960436731111599687520624880065948321943903351178591748593223,35536604094595250968443156842616392,2414407931166988277515750005130413957260986495899209,2414691418239951998797125207184785157957817412458060,266529037053454400644929269564162971213,70580908382810644895949970019920,20718694437307181014401826989846493540591298157748524627,4722649634814009722271933780220228703829,559878120758468183801602772959041115,294727503436113436803339962495041566187311961697,1393962083591657975272665940582864705295971,212686864563100137711684613937781184100,559878120776602071095822210579633765,281816538684202956582497904739791148646,8425041082045989695397926503,2308629782568823617723482925987616550819432,8424816769656296485252339305,8478009210553350222332925548,80390976091735804243417845296546263180542017902190,11098627950186529889689144961161953352884520808840172134162590635638,1038482426519775445096057,20712726762441417135167315710054504161037776709543368318,96058703042303266073033536455901820105188572289993165607742368156587651,771894695271937914951006419176084209824635548280311941135988318447985596038,93319692922339490690746725778418088023529333685195327763754067320477319,6261846796260381300848203680197163704015233713921124157899151354387189433734797,4601143073197098299838614790882188072590,27475666090714139869579276503552695750665706812677558018087254794986958257851704529022665987741,124710547331526497951,786999814230101787392637996522112157115622007612934578801585918928037713577,36723439874639132944116151736528685927077550,36483881088327079470349624587129402717738672,37692564055630341990399714064117582786500277,70581019603985004606715928286904,96069313260510472093827880434828144179153077101188301941412182764918459,6261846796260381299241265635938173428473271621579961555375767768983679187130052,1022704966094704509771666964295855873786500877102915948841713852664692410539183970836929418963,66674807898900721997907977823127460678433531251263600071598152792410104390141498541007539251544665677360789532603282724615,233350501209776006532685007923184668094678038350915895047862509642611048827987097558976314996791062,1041729107541934894618447,8533844848983537246489581393,25962752021862366913267822138201939,1048517509358860717889364,69909257002875335211928843458390,576495772315336434556851234006439767,8507248038050211569595914074,38803245693227757678421519348375142498998107,8507248038050141200851736413,38803245693227757678420338630653635521320800,787004677630720081713821830928806746973217226803741826666173657112522102642,29856974723800044138110248872810355,37484279947431151083997409745246068,4646863663891627600460940204167673255798,124710692467061364599,124710595710038120312,567245862637950685594807562069448570,174235018351640168589523038835867598441484093300602265671547,562238000335197785867224426035689052109185934568661003918242902229555643954217810934111823775482983323590,123125280257859655623,1845983221707,8369173125208409307160057805,21268923138627950267276329494016416511377334763762227154,186099059679777741896910311201289574356,186106605033259536524258129440471193559,694494991450978897979650256016656112422382399378429912,40242836263157024156127160406874073,4646878104967265400450282054610588899293,20721134336728930944361223485311029257580473974802978783,28558850972219444088855920334706657,8369173124109462812522026979,4585639426092480403277681792996,1040578065088466581887709771283143219758113296761083088224964923581286138294644830150183071768955315238590780381179,25962752021862366913267822138005501,96082646772688163001838526407842030311712561289672060399702410598127615]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 206620965315896867320172648992218707601480512619064822541833846866115258557894427511159584754609069595423883761890713399106382341543262198087112489128298082228455683852401321046552922504229665698118582092483405516490033665624005910830744733962427286892464407684546290927530360850560754748052572900538035041255932091319177935620106789518141855227349240505250095477693637104642082603683551423187044777303600344791733389929646661214743316113453818368352927977403110052207941772817496319569284103857076942727627528743658647903898694138033310594097541146712440048839613961828770691123165217949837787344203959350571478523646743218383995508634332130958870390824155338936003261055389113298493423987788849590927702424594918150338409964436406901268017424873609142023089769626092389117055329971320434142555616132805320242110992584990961103035699690544667988134578900685740638489717811691645340322518471552635531201023964859083305456876447625352103349495850887380912592936400416110903278395424063171152618785034742561426795542801486756163568021612669738270627314548941112948338449202963868339057834284797867747001157608218037972510037702116594560355514754658008290586539271214374201719095265924769648359775563340992304521887734579579718417027538776114391670941155090648297539022733449512492597604890435290768092372251242990268574205178489588990872287644330367243414216106181845510025092007674154064184412626453197283610926525496311583642854120860787061623921505667651478424305851008578694818727346553740801522747112204959833168278235480985160388931098125143681272875187668495424684321773399466234100422943508850283667105508974712272827086040306868251343803452123190343201834456987837231705944409310818886031796724770123575917323996880510656774909182950029876241937285897792461067193647381211893805208668720484485928883297548587824426357103106724694530310489945815193452673456194108802546861297473249030385438916754483503314329708552505171415598524516599475423114561776841385355302054755107818449555878509763001303067669480111851685722753282754076114600975942131799517809659699291993845019877842153729663220218156454054614704153713032222905227809481105908553729460431112495037334122068186845515288659886272014608136665069271823803187401811510214005469396892347705103263290286504444703923935408015199757905031758514014573604366221874483872646406877771931198732330979925282033426046914559064564568095334750599149583556738656989034695173130359956880053165007361701376325500700846839553539903793505844881840659867488136644290505182997017877603503732698449129730399358128612816132580094602347103591973788039631528943932506023550644206774231409230938124298421529760426288374937419968021927798908930440293393080436119728384628066880750101577898176228922782609186271830733819261408693244540545387780438676551613140783714523193944300406722404118250492972619764346586437688552279342736830649139027440531118172650176190390527042834112958607557766282786234119761200825168092561956060778940156516000243045480376935062781707585464911290089780516111669608188779185526405136183875434595669360582305529910702875079388157293435945606683823520)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [307071221517524085315119916800511416402,960849641933432878876581883946120675727643201126766715,8139014636096214577498378702087040531751192118688109868857773609147106720106792493990871265342543320631825281092524175,572045361890577191591300555508926763175518184287290801993155088044150681205380159204364978516844035434123789922650207935371468,11390232968804487957414790506518067629257512380334961399710072543442,28485279507790704528629759524906408166861670146345619512757224876176299082059962845810858760450,37731153500126742624921731029180595855256350854413612036115815294904440303581508731728015868170018738011950389509,4677450348870318467740678905837886707975,308768000409546273563686321702556813418220591377,30506011845625926320801134388353298,1390409297913844711300695709045651067556169391456468499479763219,4722649634814009722271933780220229753110,227087555755046254378587874326052306355023043595244797879098075909074676979991,4692071856823952525224060317288225380640,307787725939031870797081562267364207701066946850,1047161334600672230399935671234990920735951614492765735035186005212351308304168358124833577252,10750195229504924530900638385899874640948468021,2308641085631187082661297712012207502661942,319035490701515105785146853529234708805,20721706229928632769135362788915068366131907546857347443,69832011851405051812449092824465039935621728237967657419985354923332605226331931335551339753806175671409980062813174995439,4646867233595717843154934818883899595248,570911811031784087796875900380322289,2529505155020585054420426091329334014980313973168633,4736724327756878534389210805982197094909,1431750682396663537083063000023630468913314553194996773751364095]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 991596247988888475188511313558789352052727128638736141525367783966221009762906521407605188150985408796436951182165935923306291085942926665743278960817831338524687784552779404191760017594618546223116627972606969170905818385220928385026582145906840791548312071139081718621523656681109265820594786667974271544588430814060518963869517477978528117340575120643103243452435835161997258976421731136832893684079224478444840410891391797175140193394097629642744996793588043795538537092822290493446298986498297404815897572443076310508422939137291556393161475308805100079182893740344160341350104386826752839715960312768706149936404988152190877772720201398263851592197801736875483390231465491024173194607320532768010970499892563794761318607576344603121660553604123667545468772787601037316764076908715221148659915235198780392594092455399781162161578730410119073863077326841613942961714071948994443562605632126761199413353107798944660639095291601017607511509993864971846140167160620166032680755083151650971555334388781514361548832335233256757924804566169843090885936104795511801650517463385546973226788293017700483534326342348186688737109499767247795710530340670396190482524773002858348172719706290455740271711924464725846540167868853192175903284709603808046991131556207617229550376949353224817612546239690407831243050893589826791877068909228843957491605702601951133684313167237859100891778639511500724753623553719773127691706233009041816260238158192025351180061452521094074605669163673754198495812431182184375512994609421948576033464142299887621561882781118243737840679278279846138715412855208249730938628302839860748392174055312214844387008071004615977461021464346023468955656500085791848973469716120303778982290660724986923646717500978908488049763238548692752771841245285927934807798168168292359325898040348617964350115820663818798009239799536316641890164724057149088725732270393599654701827282608538544254202799529332343200804800618359530274925094437778225988804741733682702398681588382691410974042385755971556239663207602919417256715134218089172900370804766981022478584186489406411114569778006311702561675726225653224461566907937074153344362076560545447008984253438152797477369714110482412229854951909545211625525177644272526050631902237552399120606478665053088945234023958014809047581138984274669605428886982248113073132784120311430703294493911864447732089478124918637986124126356549113357350716709091698495493907042910394324602263647571231937582987842313634417620262089188966763481470629633502473070966842965617210788522199469099018852995415116882015404594405937512205285314510986677474378820717245070605459594026853246463589372571891309887371652856483721503513134282743719181407640682176772827378175166942420356934692438139838781687094769570724227853947617808684198174221353446908996035243543895099135645424195880260572526193254242954032897534925237460855779884777352321123372973)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2529505155020585054420346851076971222657272957540883,24309206231140994860522144947677298678273251888,8524415509204718238824352151423955070266324247798786306150556020914624660034760545018629238014649463987828190611610185,1047161335086443204977575968609021470537695766279552534911824809871317577850690269713935735371,24309010185292383307284746473148533445462170188,8608144772372056507150445111636760249602118693748525380319946144398646818799192117567884553806279909724542275091012174,570911751599765191739505286534175328,138254397739697641925968771811755956837,70981920000240628293780244330747631160909175348836921015542757918311843559421241611860805890206104702115888065727944563316,21265954828847132776931707335094939733301508164399045272,1390409297895885779181173573986764188331750820267220862333196970,20742921001395237431367509265355252592600721131023942181489242617028721716212927316001834241860882254200394750877745144765240,231021847237141306626021286667766713731179012867315350959147302820194923211941906239636901063662397,317875932857818967546720452556977989062094756677,4747791477667528895634071542217114668263003872120094054973461325025054512289784642326399972666236769313045097977432957605317286734,3179136414621700494063995329360,169926008843429785037762635901790229238585107505348134350759875520344792856546490465941929796351315893668885527044016095992323019,131932667509775666342481762157489285798451190345569804456179759378406576316238801529901408717579204396770329442112205874310807775374092471662374194263445857678655680563735681727655905720538813962492927]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 32598851989425194900083585861944534911838790192249707918842127154179300242382775171980177587706220645530446162365525226469260668628264685865603408580930763892031793395595021233695059057263508000166446477002126049564930046178249703801087863951028620561673972311339267462522072552888059179086968692682457049953562956062725323593415071884657646763153296138754996107044284979415238092137108076511300585229587007252972296114442606709364449845729398007604290106306034067124044075783637038270967474392777986771238770711521407825153736567162679960034881193417658496965877765398726010169461796907508883740866456621424338476395735676436089428138590547263302093418848656449099783747139074002996392808444300455700217821675437027881449026640314449009333946192334252878014538987441694355713553416023043917085531917333964864931953799418032791081132697022323338141334023156111497615460988556578658949839471493619229941491563020840273975948508520180416342352022545784751212537911293636213838522200195209670177095036437779870074315986250432017071566611792895190391726014456374647417472460075812673537474412190661584781057467580615128610455064920209988342489332629938310751579808149085510851565326187440771436046611163351835244592712060867577515129846093661038966251944027998368158995674630951116323895680001080061049995620917711405691515180497902097145122321847406326571552090240417454306420992764325843530879346035439167698318580959127465412176924802093870795204325696916503417219632669149161744577740671749248568438854890823886504147461062145199239364340025372659623903146813052517742278870699158879917547820042481081103942167790263544901632944458246224318467557190252391229438278020143556597494583135269465503010938489955892122691148536735010330526810831031118690008684752954958359759594773626196809998278077091062026277337982306615480456199180641750387843891410696972821884967471763723991700907833129671427541099994256163589953207573024531279212330989319540857069877945718257572727929863097842429609194099434977738626338082521592928462386638365050507913908808853417878310098906150547328369811182372289115176279154937523154352470738702994859074193857108256424750022265509412730869897263687232756852937231814060695680684536277220020001371611221231784824110908235249631118180479992298816861653167449994471582193440354849411548831826535763622343393054277605123960806461829952983216341529493492692826996127865523129182976758781078654053819687978038810840009372857444410668065207208459337474668850830029985322583574401206464961976401403874866297976317568142895478112140352030349496225483963918333847725241318057247163579866973342033437516965570075811454264219602261632426806767100712813229302134835973406868127326341960978773572646668584333694372623117953974250118071826875253936452027912989855661)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [343615903852027070285589506895770360855,10125714474249002219938789415768442064013990936,70581019603985004606720223255734,37731153500126742858569758510121123604405004027328581617419739839290532410886805474072934390995822069266333670585,69699441624735570963333232794812,70581019604872646338391249362112,25962128096455789640779783964761281,766335836032264533520930661510751968236310306984729797,3971621166606895749334604192966,2918428407213271075427886747050593991695559,1390409297907858400594188330692688774481363201060052620430908616,220668398964796190741101490288544062666,2447661063330048514262043952546738483290726034414796,3442493784981091418256171347775857932915067557405072661701787610262780293910746746023156943,420226988717158708554219020085695846605998979707033073483994452750011495520375924694229,1436889230426796464964228655250209252182439183258590424,20718695900459084385013927863549447267439738014228651238,2463369306453343054745484240749298186749049061874920,7880733741073656191928868073,38432006945492940115365307694155318700121335,25962445012733952466680137309920505,1048517509090578805071098,311810386104683416773501146569926058254933204225,38803160621662075564637694407562283414887685,25962128087993308903481781278219527,317867902244478330172369819185740261422851464464,8615847119681118952646286609,11094029091232212121637721985166719214944082487161306314168275672341,362234994718233369408034506071582579991,11094029090888933120483762880894449480862396305069234145990702898459,2463369306480567637941152995195307696772287742188828,300738741192617592170421143653211075090355166495,120638844651531345184,6447126993176039040390060788476474715852804208355650775108473385563921005518113,2967429076082324603288062675563905038327076,706465054343962390094830747719926955828625447871946021,165332871425423140386846082069867774243220651268054838254897,8589250751613829999698681139,568949567130793450269223302164749620,212686297131011091915947022957229284661,3442007814216041384870398491994978434043955637817935134957720191373449019926162484686658884,71666042033039245346524787642311787523084052252491992614522080612622205194875546087891294741284107231207581309139704454489,2965936436101975862301318639551676278778356345499007051856219143511388,281812643986190080376190481306280533342,346273872986520110167428100701165329772,8615833542823565050775149934,20721134342616278676112471379537720155616171237759360368,4736604647715057388942800685714453142898,536331471165348131841694912442375539,528804429267223776993679060678843764,37691523798894125880645029028599534533320058,8422398622869162047550102907,123125231877737225596,212684349544309284904552044478621719934,1619390228035835811047954692785619718929309918994472326,233318030856313234572496354707319558448271700781331500467070385444849269108843225669486049798397335,2945610459656908934465335706490876146687385,69909260629505039908664060517796,69235817621356081910089396624813,70580937397031036222988394536369,70580937397474190655024633322931,266530579021719426558960397731397770676,70580937397621764607614309735866,424463741597394712817303489560193128460833830248739469625882655807432575476511388310990,300704103149319643805271543994122435041175903695,36961719940942299985666759426975561941097939,85374812417503805733884641100555489375874628401213484415983064,36961719940942299985666759426975561941097948,38061779728822625575665747808006446079024605,5040496584281934004780917666464718211929775588,165333406560377321283090851757801561310304605767895347207653,3049090863185741794790090728813299284123110,1676255429109109260498482363024176711849967727086378473,343615903852027069252409709181450132971,89399533036,6099021789745601192036396875039188835225489042517808917914240273941025695833586,281812643976286560061907439098766040564,571898577094515778849177611572888842438082717382010038072131116919187954152842309282256966383451302581241770963360416827448831]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12018082471844348680484734625774020587294119680384963291821993921830684748488397586881286894934087577151315376523133551436200914926736564928461547622663341040921161772492934656203370902321103274297867171396496160325303722705685321370243726621821744123009459534869793573632197430578214063740438155135053385687282043726725434214596119518446116339202910728427773949496707798556361242598489608622407225638943725207801013575560654925319093900548039819975901376971120818106060128886123250381832104225465791809397710995376418686751462820272908444684434604359065034425690654122873598734951271578868502728763262762053182064727820142273937667003915174176675817880763183016766811701267992355444045679483939110041690828250124036489552430813114180661703548288336721877694803655435522274865727136165728541372501547047343146174818444190569605251693322518145457311499937556731797637009907497822958557720621040240976786167647594087296629977717786218759677238904541617047081469268570063915485138757846218590164925401324620622765004734140023536515450314410328457151806051236161178544671008339977860871481689352690374589974746027200783764943783918589189949169587431147372373075377731579863795484890098917471715291387984793713313774521140190184256274299189302241253571022007154926312185107616301857317233279240151767777391578393135167518880757387030155174347160702878526991227268195098921961415882157699772439040517085095683004649081977693992900457380257134915584204242694764709214380903445333305204730070643930105298496567841510721458759114173735492271142432191258165050410685057260455918300969998461376466472391931186111242828981831492441482297630078437854465641525391749270855623084844045730875270306901144885184719066506352747629220759572643556441453605965439898866797138748562974123294321959672857950127791720877133660526479892200779925294948038219764712075899732168322027449321390319951770572447454194353226379193340822902128201280037693112134782305495661948138651671961935802284206774290710801156278330415159309371592607832858845018027947856020703392673434283530167324759162596105362864907602603029724138436374609394395304389563152098726998393655674445167754047579314636819244815280912035553872574554017750110810708804184646484910627180907217431359847870296144690694051489494420618845964705689702096747086961923724888815872590937446647763197533272686732218136928412580966167253963262110095537771132870525478029475163707250473826571524555051777745325272033553638907452397735299205920483379027653746396864204077851608985601100366805637839274151908408569482000744824298011420436131627241961539542725263114096582445561378344116408059425254496423756383862504183652957743522442276689431923661427302917588613219597536333900790003945629459969661847403498622148803867655113048104924416000908365645434999582713495393357609751015856735155985282581778771651711089475475685627014782816143405649347156137164539998345404056788171821986478284851664705769473680494860989215722571917806684135050887677965763262073514749987597091334272199663721561867595231857517663711135174662223671948138097707810276266062004880)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [32453915510864816127593618721709571,15760761634116856983290314311468079962891419451901225292210520854509133188764356889966815656286682142055947,567164715066326928920753265366277652,567164715075998335477670298763927061,34482156471229982899761371091803691,8466583795917415148805836886473378888875190337600512408995846526520324022314113126102215178426067086319488382932196909,29856974723800339592255804840255295,34482156471229983169988343850311489,38432053344993552248673372393929582379540292,20655268570682490848273376630745853259656901899462582094,9833215819299001724662858401017272291538630223804027379547,4778289955843654279195510626315360176641483878654233292153996004177112004241895346037480742497650895190352235775682173448673959774,528804429267223776993679060678844294,352920174848340596924504339824452706183,8098360458643840469896011678,13364714111732348604591701054101844184423554263557134720997,266529037023737794630188147860573528039,4824313250845075899642571645739783384030685426506880272185014722965032088682945009113011713277837770158292079461648466337937334248,6140634571923140979348557846828257148411219967214454071501478429127974397779948,126986993608138514524190900287139235908076717538117995395001918948651789293266484575609763817635707648503717881,172865529737067910783984780016107364092605359463323074056903455840034794343165187659793142169790478488726518821365124619968894381018312541866612072447]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11201283919079664148323031731367746900992979729168974631581528703431498664828293095817240059147885181806097840598741924324797565912335585322243985763679126718391515030413911333653797452937297579203801269092864502633913094303785929068941579226592521517869527061207422104963282592230745027404861881370661552501242638274174111497167932536757606716908680919017628362190058807555598139731423587861079346160911075265546931807067509322694653482017830470493280984133985900047899591250906028452171119398284031566135136239116631266363543455605335014780197132256519683762433228571466481793124600066558529099942363379514469823750035634359160841753460538124734684457529439851618931506202047134888274302865539848975758255417247764575480568877481709451741491813979226275310444095823200266204375218636880476909001147424159021999840271588314980094827227730947453519249753467930938536580168172991983101647051594254368470849340139405921629550079423393173309319024521304329469965511095229786055652670868041851456800803550703830035953587069625033639732269195764152045394166446987414202267871124477193820807299420506842607036207357529173501875873767550736145725728858678474879084993540395469889949880006640512125377258681919370737483390754143031622718301737228343914665856746653914395434513093656334408910800930672912823689436417419820142654781428702603055012870488921458717209878315723473590090834727405231874991192659262652030748725938979046106815771091973936607397205355927873599588553524362277166986533284293364576502439758901052236192674382672976089908960840791067840904045656616769083845407572553027253515038816024861884645707122637173973392018693114528633513854348031232171044563650426345236116236017199935166529221762243544709052325889131599465241154431636287813740969435867531302958802647020240746716539106711427137721630158143158113168728791073122287063144435384171852365407340720837763656274610193712872749908694861605182270007969278085615024756107944995549813965480017147040112813636424400544116817460630067664723949571098629136632881163558727824674393214046664919623908396401713264388029399848910819434800026660333481787696547607299966597372980462601604078608564961162484793215667548948039621205320217368123214169866266402256905628322712557669400102122570909103170411989275924742527510410685489819019456676521521760619788075548385658505019884198706123016054591214487383520317638829373106334197908681746530466328085218594798415014119613728617544792901680674114933993788451218536050142113647359713976614964257187569952305402942793914926371720158442596614168533478922238003982938662438041559464867836810859369505158111059741951579016801997394828773674931206807580074120188264604539069677709965928536249637296864503821893535045359990860987859609767099726059463590605882900180131361800184615169072267877774409747213319208364881288239043357528840209240)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [29856974723795912049418941108756504,8153971047084802686198685789,3169205088866370713557492834399,4736712157835671195200899325692905660512,165332868438844990516049939333100649301861753568386806292691,398259111376151937208877702868347845508385847481078776231122706648,8523184196511080911075562090822949091825408006358082071305245595350476208106106200855651875183586806382153742678073632,25962445012732919394957818661871905,578199712603116866558250497722917155,25962752021862662169265993644679460,4929074425813590516315819142116475826932783926958391304505,197679471065083730785768411406730356432197929509188,8523184196511080911075562090822949091788352727556881590273036457884090427791282530844076105115932240816203590845702644,2595941752738825519874689090051218691430704240566777,3149771913485620286238226824472514666666382492070231493242673435005735904740221439]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 12457598110850595121177306469648885802964713479135453592272187995880608583399393106764951062065797752419191192399142802901568092754325461906179935542157270296770070705283745367972201283827161920763387493122355525604958626799245899168047437992310088307162401094988654086540116501334385243757218890165716892728167585948662086715837257530651861707228604099517567945162184837187544108947108196957866809383705690689981417910092886369795465597452704276559851409669796366471314787557096469432017663096898557322138388888034344923507550730100849555403419129341718231142486210156948885571106007389544104254407008305564718332864342625875180680334702714568287645979087180054623340332078018333801073375058128140973064713916737853366414474589706926695027655658062599539856667202899302387211483751863940688171189286304570055693459674107054940285556834119651495409996332307992627919883023381176527500740475598442952526085930223061812401030590883032610280111279990482215489096344634709659767968419736109910565620495009855875444466724278525987386539776896385161174238544148203413351813167809234194154482136029424053398566282251635945128316448771653085710250434521888602591188369485032143024900163590759236547286671628940113275763311528118739504394242816737378445895474143712356269356369949609655046299669657199491318481462930957722797975316036042164481848901135364776496025926846250167453518029552682097233993759954049777935804105364089303443129048052646217678667547352334276459987796789444982181293183960933515228653804265722940732756238069941571629713139357708431361920735823081047472443831593280451493381550340115116094181308944255126876371238617842446937146407521901050102722665729894493549324997955972815748221329495405359914234806732608870763453276147910016730546716082399370717825451233845731826668235260931836070467094332624089178218697555915638720693155690025921646897258434805230713067386207796522556094919685138273445963044206864482633930281793159804457378900134124389115215174958275391342266412725123325206156171846221865193556431714751035206541117364170292471226444287030741491372123441038155793730290003536031536492965962681046630118538207677077261216567321487943033096646749602002476409938498741745917682893901076105041768825749254906460625706210231250836238920089083282698296512477162744598403606583087940910900436827847992032022671564753392404103185716756196533419746506319576863174759745400960730357375515350563996857974079144959946160317525282351199852142724070581467393562857405589435192885867470098377803480030381453317943572943935223833559303985342682394431321093247054383812648412803280022894670602554010525355846882221747018208263939625512904247341095772172963225346810243391900848428460828646375706922840671678238951304638040268224021806979183559412106635697230622693088708892895422634859822601501)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [70581019603987148333339675501059,4736724327786591513478630894235364532740,1930200439218148176947663057878720684682103608889483567700793926739026676866995891893146453011761046125,1040427758363169056527778575539910777806195401313095897250126520737804007162619620530490523409941471640550140650171,578198365717096877491844785788265148,8615837084598515163938792125,1050648615683400778535276288991823060148172255691320636953654465422801579245557090403997395933360818100177310163647,1057562725047086943558182919868770868356766265115306730653016730042992402615494497661554525784605577161903326732994,4601143073355558255924246935057416069871,29856945022911246220119567628673780,3644650234838350151290476471029,281815158975263118242762268244865983224,25962752060549764136457824438625017,29856964829951874786206165306417915,8262800934413441773003252476,1263271719511023984504969290346379497153280,4209247616116400833391172526849,1631358829650352800327723979126577397204865651989127938,11419337386788289903666587921644752634421617412,993532060070341154666656224419485516080979986335393817862510592780071556879553644253629565025516918772517245657866,8139014636096234739029247790444425347735388048059546155929686776054346195384616485963459858012226359538355176151819023,1071090330323864223184478431647856582073034526830542173272748169823951227724938473490574760748175520421443866305310,37572784662474171685115251878290853731345184,8690642723121028798509690088117465684534272910467371041849908625289389822116953171716445338512467091932082571801895714,8424813521750158885031617315,2967431071953203042390838193902156728083236,3049098840014228273622048099685781098832677,2983764625565408088637080175058881602233126,294861819739838462522136232408416837793989108519,1071090330323864222950826328106277405168477684208301113790610219097211553768696009180385548906887447731498154828584,8663553843824311616195407103862843815718447198666181007439001675588183156262350695050719980458307520330755304377656105,307796251955655624590785868737170799366794748714,37572784662474458887204366086505833429836590,38312214258677607993025849657743033727034161,181602997808425230620334098615538129746585768862518,37731153500126742858569758510121205123846072357228656477815449561228577992830386953507414867194492147814434448183,4736712157835671195938823138435496551241,25962752089563983969351706162406251,1006759051896523383406129779140603062219159830450845475374334055531740958108999119007217117784419936107993103442917,37451935249949211945863726801264775120167911,199140839028650423735904318740554393943286360155112,8248601466068532256991327114911747962010605751316714013276653348598507278492494481595835185387361303297508860405851120,406687451197281207554195335876310432511056933269996950629632822085543535398882319115250,30505982130226771147741041924940787,3477205684371445539469251547009517028644019024693607410624077005766796663967425439643378687]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 48073508947587388929636475747610314737310189050653054120125674997651664381013862555416224497773027124101667913353736051322410266976310527806145605641011103968308930637328641820099256757621461900421496797684851466771391499140375880027593098587366878777693111158546208544997377973637620127827320935608950939325819534190681836224986234335890185611443291829328289404330067257283774863789126442347419915691957515875293888147831378187236394068522286187610278722846415041539765955271634751706271911145689115948122206724110218446525015768342891108433641850533588940026930694421807621237576415766397558751212378259798404733675310246802302076227323603862068394303388901206882673798811306385913786361110373795288915012910316913617631938983199878947001209662984203717032331611375929774530649583935531161968714412362055696127751438462069444095775205585501564095086719315609860603938299022806934220825517177403922597337691422277478364566344387613510898043751933714047800111975682815078104686481392833108282077092027144079131580263548855658608419160499369053143317295287542991876857006489048766735767756187667183572549059729830791514875180926671886278374644111751716649690363880874537896035787256294024006071740014023680150449698037130541782594886965572242366944116046430520992247903100737946578270722830292464543729474895167545141349071008469574584365043865349073582427929200066034930167193239499450126031571456204169497914902977690076625616803382934342821154066984827006749689053315364762212805015857946653964498934164033399382974213195076989042041885329410010751924501133024026427340899180374780211544447363522518698558510102038301730779869394698815211007922105788581278132781008831828086564581599759641874857940674967979882185602063132723645061994918009703199815720684299963712990018647122472691766512192924974141563853046767460346862437497123107007429281243696915218588119454336710480558630263591593643011489790833318509626613062034264577995503469494326753003670373381750782568942777746451184972651622837770730329753856196722526149902054215032514279342320618086696768866231279274814122520038843168204929414270495141692898188783314693818892863742599734908225571484443601743392215463452756028804551074373284993880222275587032706335089013521327919748668548006001506307528278467736948488697963642758297785321684948019995738616612615836142441375959585751934062748895826624708582343717148390317309740868406608118630877170762715815128614638354813263260338578681666731332754308992265315950024593986511987424559028282279164530814276055026076277845372505855106404835603125859163378648982749215848801852557313567530209789426234879101362460275807220100155146009067021142016875224934722055349285179636619295453512476418416022036744206305014804103138495847617333683006319184232396877008431771613831586644949326603969885154299238708167344762058296960391172942565854609235339110642341087917495662111413089291225093583316010819864691499614395150244898881034643410271217259007470023847576990399795627414975032906222413302365678962258180698305606)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [34401264525766285732600836907082829,3169280052007283877461758485671,4605853698745940290352753724380019971240845218179758498220183085850895069688330746340748824366641887473411242,127005341597066535196228182304027810173225191998260997260578104025010482547938211179631331789652615409076118699,127812653109895040368315191259174144776385582874448232216133735296474679400321357832071978320347379650743346348,3644646609242095474844290688173,20179914781753030700826852787462845220233622881411638447,2521466940747445184735869475533181681845990113256637,2744207168724452118981776836178777470575806,1038482426398829167846591,36711272116292291327267335324941470404814016,2967430407258055703266674675349132964373697,2532120709826915766879146013090781228381032615957844855182839300282712442436660743436690884468339868550727985010315470018,3169281252668782003083959248067,281811264752619217122040870372619068612,80390976091744444468799177997092262305966068704453,197679471195780738166527039363599193942356622681286,1393962083348150193603015755314243567002823,22168329246234793880478366747381064582032958664,1263271719511023984504821680364992801776842,126764632968600560843,69017936546041208619382311560396,26773998929514030035090420015408335,2814936044283696150659608752770706909013201,2858492187249576273982920702521973240079571,3169243775968373949579543356628,1001911597548261607225290861563979396031702,960859507292541320435064824582874571039708229999109336,1418091169582039409928548639903269593411019219286009037665969370,8533844848983805534306936028,1071090330323864222950826328106277405168477684208301113790610219097210394097278578363572096557053307703250095547613,71879657775652450813851413438625925999550112729021063622691704945070007193518412209830560096501004650001051949608793646304,8691662554417304408201853965007794590706790786594761669890680800229974364999877386365305921346567029717616208677807334,1071090330341788469768107793417976671598284971647033993728744507545310160396944963174888395454904385314979707987179,1071090330323864222950826328106277405168477684208301113790610231071294825232706794513145647922886590146337575118064,40242836246231619959664582663251185,71879655312726707025409664044138313874563164122175527069702544869008821718239498057926784330674788622359295318415542166776,5689246091244805354909761302303693099005879215418928014585,2532110859325366668259342943330756192477581346023027238821171107736085026328288744077987849079070615771680317955593315581,69691375926674459633988532282625,162077213350514486048866192301514623965857051731003678237954,70296009878328202652423764899046753274380791763506331471691653401687542080825188384047158929946835604775772952223058863365,71879659007115891579729188047848175512697753355942079567938111923162070787789365035956021499335262006371590650423989609735,8774372136760224264712394782093008162849387368198145925371886813055793568974790936201551998618289050335524668139742473,70971833087706938807595054761094039223618870097391106206272566668194151849343275205350900927488086801412544764088047215882,4671454717468771147471214582874663558426374274297669705563320922292948493970124390462760217951802722169284627840741941798674474253,313898260708782545712209878884870376852080665877,309093760201832277337161458693672681767770687294915151768747467742643567409629913724411838144523001793303240476042518,1060869473037234960755577403334651572819125111141036504132068923981501910426392730327195504031600014372285976782103,28272963882774388146311520316331514899665290568225606050034672014145201441,2447291985643092582721427935853566428438197040162084,69691375927707477293315879183657,1041729053478947349439789,309096015041242315514254203215202644969575715125839227565816287586230037408561898919765785188353077864399010957206833,1071212344503995057447370356458525819112630457354404074240281739829965370309373540505560295568023883893850127836466,244591987919657471765626453490220311860,8775354541516768890246953863384567529685286725711084471207685855544661114909047648090724311359842970345050105731720504,25962752060549764136457824438822201,4762839094584240812177581819116392763801670638142961169974647296882794421430450987257819861574787096642740729672143532828089492794,690804152284040838519047459301536536998622868762316547059268768747773587219857727928176698134229066708977192974525759,8774371986013095714413169279846624503140169189034402729110800015262782787205013044052361065192859346273197793717888323,71879662700903629101798948301627362944876625292242492853366530800633483743554086539642848484082068929308647357863174448458,24309140885626566414948165253199162035877815627,2308629783948007657686096020698923003028812,39516258406618696799876355602412338295057181280367648722612352704070590789370241387366408561428181342203194459061100874165657293399386,71879655311524106425673281167857187985049839491014695317649159607691279854506528986460279935973444729966836352079320163678,8775354691823494187772280448311325724202856477754767601339554782825392371190777756207667482877522828339019630793303393,11944430648121862953622955393148770850704760804497113179151629724520166279927626796897220602180005145578559926940054101687252200997321787584027468457519981933,4823762012526696386703656689747600290039069179309495360022234480694400347305613270544458046884435858778654631365884165266291664275,21726818087937861406962044560003100639372194720241485403962710154398071388060429843429745261475034006555883050277334263620826050357539549921519103]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 112517125236397589861090130995233989741770388180003670989724947617580395274759959838981682769123031947934910443850596508938782137394751227868606732445493432267147234816907366453253934810679435370283578067116014088256297373183311845206669139755666117375924974391499373136495329865783698680125661614189951579265771076064942375070022288994127455611006603247878357773211603170847023858478644155688291934968295889819301305283221174977822207014547477425139861603792619144390513779605275919671887657980861109640023280097063107134258213819885984901903801217333904978905629072756161902719899757069237622462090320062260315761160640185316444595302510791904800869975367368721289014216021770700607649469232313092603203463390658523034691837517320588850997195802267305025301131870713994660929970040756637825233427112266552544220790164367316757917395801503674208332717505130260966256746111254234269088839724144803519013971814392054917495414386823367328732061955290055583163676083162829108384086685665548280812230354474548130274291531238844447854057459093792060099536138383060634071552802722947946633823132739695158934206367303872390988607750757066167809091812705314119131979852085581372319547846948544139211681415475639246067421383972367698517751788073744921498108743939588213055099861201353494366127314235868112614909778119745051987721199614208558592615384675918014904359860165327928505640987355626815186564183790429586694876614672183459683191375825894583370081183797731843347570667489628432975344923241051069835692342152546355018079521841575476547114966440948569436385884454245028173751928858781942667964209018491473935134383500422203979227632938075177790893883254598106370854764652375074252664370850254387088848968661063437594380296701783740958188606826416871628294904860003998188949789808273060145943395088091978311697655153904824245561084162235238483976462876281552733729186239931286171531023670416914922489289368012451969119127363687962172656167689778983128633347489578528597407092233854859693450322614205147901703587180441074978982798597447469100759820471751098438273913330720680812392122188217686178014296785006478898227639519232819712316960561648763225758190590325991524415275137318939358838329748417299268064458635752392157168907604655435212091805533455279750703722407811579628684439325854661737289810410387401788880847612626625506606467498632524397903597284734997020751273958685495377972405874067439207569991374247174444380996627837894803667446757425728486790154975516499162985718297652762062852450576341828426976270666556456904739258945569769457338360755093854621893041686387847795986762788174378130251121104663253008124668032459414610559403289014781588064201111391880361848419957845521377108021589832497650866295101047400156350886503179147971256737804910701680659088540572301701231797050464396593214823765340226376058871348969183752847918487732292192694529615310027594685114548248278337966691197669595774297112315395586055320111483637188652869775614030254283368372059951995172680673597396791058647979205142814390633856917134049547405410365993929109)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1071090330323864222950826328106277405168477684208301113790610219097210884746340053261691302835339268280652975416864,2446560967188268141716231071450172183693417011848737,165313915770378687704909657613737007891625561385873417807394,8359164087264713814927560180622681855578493137701052334815651571478426743709953627746734275599735296670970666509510179,671103149185843598912907939251464730096082999127083823725294622045650726334109122622469565006786608888573878979372580,68258453331945841901826240789914725627489275173304570732462399364113895747396399080237370291106815366429173884216921925157,8579824580436797480734267278535399830433652406399971694309456564198412974611263325631451151491704227664906263407470118,366235172886639123515642545520595690697770224552007653850872540039354215791597472636462966903319909934567066376961091831697876519,8415808078533438019403049339008834968844969311950741537580148649645962242229543444039211443582793881909358051297699368,309093609840018213758494503810538969061391641006203315776741313274583663627725804167995952776199978774758014708721193,8579824580418442772572120173029881590944394005540764809459618611259907198419651247330216442773885447900900360074667562,8332330728997295150750413798723138335764430864093868494366633998215469876762700214701799179828086366459505303194019371,2532096083573410015946026669618566609041577470319944923289579255747739098472550446459576113094273578499985263248244057644,8774371986013095714413369553076669422296321972853723889514539087941011924854560196577017113051984382157615864102364717,8359130418558247169254405157028846283679923958717231666174194249221444639346629024261134460872263495279915504809125422,149240115787197579546571390723594064674024700399726049290791431898441740689774164838017629439316835005987758514683774999730282275940807583279,309096014802711740217060232595045599531316967950162103755823346741976238330294023748517563295561451171258151133619760,2967432401262328458466435182600860337022514,588838136294762742517536217010205064640301187043900023737787774619802359999767385272291954692261660725966446953197838610310721,29856964829951874786206165037917762,40242836246231324685605836648916548,8774412418962604001499919542464204293558080915905224800874309086370958103923875640896608234766668496344751936500770531,588838136294765899252350967742492604586160155886364738178566410945591695491548068820698625348772792832794327732887202190960504,4823767714376567312289374692173990388065196233810200425443200851346432319631819327177846292323435946289806681601870763893589125006,40242836246231619887554211526125478,71879655309419280092472682740503547929724265996569827116422585670404895114668150820575565880667674618746551210737253066668,177986301113952584870996079066790765243126520891069094225982476747514713734726243640111818830077177105203470043551327796958695986761190556046618372065,177965702382616783133936098089537913726335606318595889182180684961458986219473413587637110941135198991822481728983292273114943937852965887712300214271]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 473337924037189909931930721277013048591809889563610110944222284376493594003502558963635759637391707509290011221616042137755222436470595707531125961789099138556482528457256403538125266056029258388889572381379659290129289793009269841140170714665275304287130124497251880472450677574113171472960717953409405465790245528846885311398491420403790352179896650435550017347294057056305222585853093240862819082386764610025644728890761806885681693799453185743964839478506292045952525363263191594980661318833614928920558143753593115598356557948128687860859903832995168750360998968892912651426196144975919213413363182547991270993923538856517237528821077808484079973598739672974516240925327277116032762803844485409168658363380997451513387063197718756982260048143663913997639785837222888190588428677840696179525409371869061192490448590279646562959134942225449078610221939786292825950788512638246611766058538577716920237891812123620146169365741210778639074660881526655496250800455087200970427231448443245152795916597341910551157136948965680118851422471401481169142298906852059622306570629678847707480098459946152516972335055693989272171030926458182511640388882504315694920106703112978750334322390082281285727744182741983189223915124208792331835125385482760362369809121173212199508361918609674185821328979096395447443131133233184997899520118738572589942214307597407815231360024537512516712712638564409793947492593462650611575356084173898367434591567265986675965462049871045019774868326555933911402609197522409808064925222107883375594872105713203673687518729150842151856343080801521924489718308975258835464603099098124319393043615420541361516396272947444765773346364549048523684970610196469166491434876135475013794440027869747265786300438983494431643308837949946774340661759978475974403918951490163361513549296030609859167991499418384293592177134871132928454319182437414141033088184125837154301013240512396237292744463731990880817747440812011425293565818181767814717439694766030988137384907640063901662812422651342857052165807878938121971495247914911702667726986601411209171582763264382252462143020725128886274854946541237722496382409870225453206737037566313264342432158152057257651910948218880397474510583087278621881159070573932103083540157902033909649558106024015724556879639723440520610391144998995288062483755575084903830537494485020708475756043095833872996274404144689444122405755992029773039094102387024107800396005153282320725968485733645495415919401432363347834530465950865597300016837117187604564376471505494713314304542404583594374003937065133193604598153455658205678818928940732951548440691494463539341849625125761541013871009548354003064840258072086946498725805332987248180026269508782012978445575475720756649483450467878056849291623154417504392996615233041502824570023915766679126195854184718788526994304677240052890908061793585451435513796305768364)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1071090330323864222950826328106277405168477684208301113790610219097210394064607483455174649316950633968619506215307,40891863462119040783928672781085069,309093609473022597370163575959584124721153987613239737903737949211699414753817939615628981276083521764571557524515215,8153971047084771899872651664,69610099755814238225426211070768329895433387067052235054616397681408859257892780676101497722745487476229376155789998270874,8497326629963096539883558038325724139029266702302434665348439824883273494652191040913802531520538935541967386052766116,69610103450203569577101915338079903357525160373963269839864290223077484287946113686159441281789215808500049804592039438765,1037271317134167058091254643350308122440096032995902669109916970810946426728548058490750003260497573538418594523568,1037271317167763229223921706508669756648622697167727351568436713834446263243004936558452417441210735937492701260209,231612120127714118981892237496910996958553022573604926048721730595749100628410,40242836246231324685605844165339579,8497326630330056318441969480183455482277600612829885063615364804732172446085639415265328244711216550864193185267165633,4671475706086573543007114046359754567703617111844672294309759762682809418300812819973706994151410892450298071916325884201525160402,37731153500124828780537545893503921474750242628569303943327386378381186979416435476350186276411717489909269899732,212686864563100137416446630164515629526,8358188295563679027733471918788857885880858382424452059600331988380214508192143055343071572170740619687191958463293911,8774372437392076608853660650372091737389862470207773384758070303120365949904475230960833183540744190258471232247802328,129500668091263733000860755438116480764811854706476087123204600682263454637122482650811511975436432156047550938,7989550346692917055403698651,3724005349912247896576221784541,309096766574868803140887127848993617601890447856643595767492594399342874050548937559844720669110238123852261633403375,10125670900159186509336246854502194165362993648,32454083909395932686888534351948273,367552312408999532496908846841432812019,309096766336293428574114503551120755417606520502666608298686438022788026887787695252907083093121858981510457661172212,309096766336293428574114511700259914356865231913483506303656139586026153929242615648720008411775046304175178276514293,38803245693227757678422257218138090881067510,36643772605245187874168451950462051877681490106422988900204703716474784448438086869876476005368178133136542121906221029380714372639231]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 668475814571338083304961845930497319517681502794214209751863390340092362956916313502865732388187132576107272004941094657145768642054786877180029801326112099013206678225654073867684739476283039753748909997214586647556764897003964351988501735841271019200068465860089137937694326018707198015550143397044997379083155260647840230062552887041884092941455528761379365290302918141387638563098550232874661249362841682491436449988371065403542525083557644727986197124109969710009085450948431526525154625824298841853597815867964138513943729472523502884447789914727840111398174981513371995157440931419095087989834924963036730881481167491954579837775609116686717562688795481047167628923763891622941524775715036476706516227703326128448397210151165570286749747090324619592839035971104456183602135700751151009472315609084121319378167539635067427748020474930210713049713951994635596223904125964441770984140773206763905764695579006751573165533320184527103167310375837540510674546692099468159087981112973000031661044346620505850909280318565321373224728707285378398562954791061778199887119269343882578635124604750094284456923112994169736133031259683988542774872545771201484418678654726029677961885097819023149429920237198863891767840196539583744402372519446798213511566059138919451488118928388700437127937162006802289079028022960143725708607105258289281638721130666923920020607708666311966114556462300956604030332547278703272626598717701917187019944332654541251431075688803343519725587693760222944032790095921403989634890729278949267534025581795103210331747664850593778351301920992590675962128716691322433439710670009129557912383831819602135377099020662684534653528557381807122373622760965865370588587778385112990937979078655278229135724392821914475780652040916252469376916310880051872369817143420124780297203009824954714816573032914096580552015930691825134350570534682571165293363740682174121863070053744298154850300398265113604638788937612374985085338608897617286776375309165387770591228190973629022446536466416087351422487934120917790576542790356643008596115027453814042171493763942717452342629733924776767930174594822762897671054233981668215871758117626099278269818236116287546410550179078954693502207845565116498921148801000229026237688391749374262808590925221001089214852614407411092272742700874040066243052346184206559403350985180686778439176541873163467437752636216100308063682298289484779496684624362240044327850810215112304846179456818183739885131830138956093484606994458281841528188859445946230005052923074756259049276267274098168436512925145872989509521759220500735171153153431039642889550425007342574542768627179279220114613171883600197103324374618548203802519448102694577604472125650945078373780536875236118892867283998193473207651991857315868082640886502708169167632193538326731874658978870426983203158193547432820826072960625415795921680)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4605853698745706638249212145247581386910611694659594040776398152549770285857136077012015950691111810879302396,20743132854902093962273964139239655377470510320231091197525722388725727097861430925074746877378296516484973613752797693586173,2532120709826915766879146013090778244320130654325084374702904891252890876280602399371370896633832199652938090921364400895,8589247504806682855256206080,38313243082525698025324901408893797280099077,38313239094111395236626066630860337257163528,2592645887387374839719173755509194379231744664114769741142790496782992793572318112867052607190076047696021542557859293961,306364296969128550531471280758238892212769404968336508954075881325481692445222020088689427151218027299307957226689847727819795809517546251,570911791224741243513593725497486095,581483918932270104819259583057357969682171282639680056655463251267946923662255325354309012252703261886349231450381138111081236,11419293827322253826058686424334152168223517461,581401256645875452207416623001797345461332408685446822417930973635345129915170819789148192809471777410752918111941838636165912,309094812348864560744868899503263862423952922446411834486718266266924379437513337716018684440851579003420308261677851,24309206231140994810990037004296457484112866077,25151406184188682726541398868077343,1020286657173300662565121083836530466592286919310316338950268086691947918762560061409894725158318582924135140272933,4605889540950461342148208304007789769239886683164192371754183644696374786512984501263018600251481596172020637,37731300335554755950301379333894514456048940728321757139418353211666981520722723913489104305380280273110827117471,2308629783948007657686391240668293463550881,130748331338362331903177042005160816060605186060583632054517849010889940681714618386401602068328340529533266850,5706786794583633090155086793291036048376462851128945188344505487514905477370426650424190552764288098575166371,5890266683862838811083952464915203003640188050262407678243512594665859307457505435069792037013098153499536292,6110442550997885676198591270864203349956658289222562666122321123247003903561999976644513818111670219408780197,6257226462421250252941683808163536914167638448529332658041526808967766967631663004360995005510718263348276134,6477402329556297118056322614112537260484108687489487645920335337548911563736157545935716786609290329257520039,6770970152403026271542507688711204388906069006103027629758746708990437691875483601368679161407386417136511912,6917754063826390848285600226010537953117049165409797621677952394711200755945146629085160348806434461076007849,8301547911656361963865820798644901805286473549547358777413661048035515356326568904247886368933485160222007203788336045,40891843652658051479112226904386479,66674807898900354966447470659434977120528452757898423513826375959505473725636374212349197538386121292005851722220019231665,81921771140850048695423332428157278630278205528899317969428564434310738359968028607086862955687478090319456742322,5566400987311455616157939597100830525013864409757426985907,1037271317149845271286499272824210218404075142942754187590559517555246350435294601589011129878163715991319844334522,66682525770471857181786955747096964561732506666795557994918074201652773123870339978204185239989008786888456313719784319932,8581055893497394586768062440396260661613395058779624137784754928216194604850070987814583560502846996600907269746568136,557107449792830809767855482862454399656463731222677337355514093027245902501338392170502380704693326487456326838843571320237002,557107449792830809767855482588847802117868456751886181425040965854439058666226315615999923169370044632294046838253383047031757,2532094848803001117656380014260913149715693466527659932907421280726909257428924334672037153832157619313934737472470756306,1020286657173300662565121083836530466592286919310316338347470100801027075746359181698856510602447402927849409194970,4563824228702869993618217069401057433245522949060827127203822882939312919342359076952911723960030197696458743479425218430795623388,8581055893350610675344697863653168124314061494568643978477984936273043676303278410333071360487142228207816427022953438,8358188295563679027733471918788857582324014442990111443742475065762002112099667805515324183924280703186605377673341932,310829153311960953909209403078381925326098901997,323799874287450980779310758940748144517532609209125307674190185811775851808191062220027265304350366195969568871300347310609614072308673535]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 68407529073466826749564195529317296349632070443751595706270829342978134193359019494241689618767437451946731516457542798641839599106446278365492385654709487990203148917086568773505371876436057968407911081957620771333289097133722418330291616772855872788923936053885113127051915974098929581689126158933956375874542457336368087540236263084662065643142097632393512402365199776588780878500250973382973483984128900412346167577686769921789106090620922567568311383735524362844459442115396515123923450031801780716165662797604543084750900374519708788694347687281397302111023013883638029222457130760949583727754964350320029191704067483867942799071462603020679863623613239155580960909654295675354288691263534741553282318599486559474602397663903620802968691950451586360650429400284937510651850249231774291947706531990206221690191771379921488438829024932612511243805030794875833180303330909754388455964209759792170057011239533772996137201284107875111594869999102353238173484407823518242948651521380119371654435351890586994890904681336592261321139845675729954825675301191195349105324922675271824293361254543417560223144327002855214093898771282205578285399723675871587359197782003525001267771457702444827692600983619500635566676166151185240418882345215812060764906270854856179498921183260742539057184585822963677371930295792603634003222404872592343491937808251458176006470219322315758644535882788823601806644066081742616342635661507212903380757458825525965184162509836298493852467521064460305353662361447678483464137004746939824033417538569449515365664977419260438424617444633802680036130663021977499774247766329176301110091414558146050332427177863544444485569625082558618970065594577385881775797724331061534333551919258354668475305966978413566384611881294117880600239252765347398171353446218347707507317456965504972957666602010918576316417521955142865780046647195101202325794083487150420465608077947251067586731258213834371597583538991232622857484052457585527384203772877874791665295959270372584607554579066798286586251289220302552355077599853843356161201992818347054154459985922912535430747233995329935267505470606416131992907286943895059740066032799552242240339146741063045300224552338347153803577843813862863028775082193578180681375811646025711375233554720621495340495135921563640294406151962773108746531760004766022071380585153218857851682687944672351120281628863146797385995213134543280264567849804391450166453366935213258753824784588065766817998754595972847085050440474415036450221244091897207802787997253449648479110984677518804893193496021826452145314386586363969248834933576923367347837667417409952629951906850150391263245400350417492233385067936945646217757418436549376183655749118560531634174723417346572569206852424905648402917354899775555837485878884128670053743187164885890101838304964126159539284628452284698966771754353957081782900354877421358587435576824943338687529704795642942651844484898702628794935128787894946554541918991546632010454120119483649199218403254016321181421064699635382094440)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [70296009876373793183972763560798575803670501115811279883949348594374381888537147712781541399950886952231405112398450895876,20742921001394185155841065076825400522470960877794590170512401447470851879842215241179927817823642856042387437873040397020286,5527938973809995756627547934736354731672265974024975012206339421890561454569746019329977928508886609773568723659408911564,70971833086654718287038161987524090022135303794610207814688839555022272288304868653681826981183047348488582647055439211725,20742921001394185155841065076825400522470960877794590612358983832256728138322076760567195042041591854830690721805282085809361,1037271317134167058091254643350308122440096032995902669109916970810946426728548058490750003260497573538418594524370,66674807898900354966447470659434977120528452757898423513826375959505473735136402463942448874187771133280963130321652526291,309095563882491048371501824137054835011801682664827485148473775843098495205356181909351530755618293527597134481829077,2532094848803001117656380014260913149715693466527660000340198843267994851742407650320774123474784547955334080804761480410,2532094848803001117656380014260913149715693466527660000340198843267994849550021362628644961034233398144276539481379679451,20742921001394185155841065076825400522470960877794590170512412966806761624769562895933956491411382282863227439651273985600733,1067908091873943697460306600351380521248677082988249374952188500638705272974101356088634587558483913376728134823137,298786750894780988009984323317946690468871777506,547204605563699885962787461979286755,8414828679470996094882232774134813097103760114901317635951055724192324019436166329323049189219244807406279232424357092,8153984328218058826672090346,309093609473049476221114350735965031778688635213266348837388682011146561432529405928601605805247582085071946932923627,1027200766536986827588027714713478274800880928734302432046832365421216962484998250670241695953524710758392174587116,1057713031772384468884767846626965341460545796409719323807061489723362931490225768669602867062253665170780193926382,309093609473022597370163575959584124721153987613239737903737949211701972381688713213606572739956189253574863697849585,2532094848803001117656380014260913149715693466527659959900282458496027497046679292390772828887754045859604335890920484083,4565178071326952422748907287929764389515943942559883558084581660840570097942415477718952761660043735574151052179085394099482766581,1392038604795187796033667289958012427578906627920468544259536500662432587241411576164018515504298762690689820988636335891098445655288,309093609473022597370163575959584124721153987613239746135278179109874344947473652250037359972800992295117682972404985,169926008843421164796650005109353681080082111510893282675733286282248061243059026661510244246590095482391439869404107772891606268,66674807898900354966447470659434977120528452757898423513826375959505473725636106559847348648221392681495148329434112699646,84326678745610453920782160559269559746310904458981437517032830389159720401685387653193690730033481242224158158079,570245937188548575606680867784091187602107549506676659841667469770661697964289349925100697336619880244632587037549001477041408,309093609473022597370163575959584124721153987613239746135278179109862652488360101056079267663424896577993205392452865,2532094848803001117656380014260913149715693466527660000340202458976775917464348969042976015940993764039378122883245124867,20742921001394185155841065076825400522470960877794590170579801314138434222227200981017332200765461354317591122150126344318213,1027200766536986827988553805436378551892548842151039750482306606957070803115709296510236069942973505869726978518278,70296009876373793183972763560798575803670501115811279883954284906933890687751285960246616384476460375173933369590015962376,69610099753409220481217288598964765813460911110481642327104955924174380221703216424296599337823633958164964499076486901004,2967419107278430314271948121839390065536270,38268674830556247156067237884168009407212212078386176007704784303654553067916079654240002599025432240110222952732839559551804250369306,8180567709741752776991288606,2532110859325733663875731274258604162896754375222171347832080942051715418331760812996948686825928455465256863851176111397,8664553383749368037824323159826589596343881939949094107422783437487635222207154738435245054793079536755468444647927078,121244073073699475559061800215028967777944220745470275077749280860470532283203937341759445184239979684450905383,2223851020693736954554802100144860064776493944234134606514505060377837253764707013380284739744484173914422326447566229284391863037226,316585083884869721571071865230060830819763323197027469869135683276132303270499347100550514455904517688636526588522394896385916036383354157,32453588691065453448841339924098351,122858696099356485903235818125321636984265002497844744988860543403398925987970230646640738245629508167785360689,1392033864445306182014156841855825355408032657497237771688653559051724542768647227526717881124584533179876601208498901311850157288755,2532094848803001117656380014260913149715693466527659986860227518463411761140298274628021356484228144010374415670392761652,20742921001394185155841065076825400522470960877794590170620257690993495102703034559750546454496980491503410618922628152405311,8497327532225483433092961054313239394790382429624208866903155445436380042276663269926728088892278359834826889758879046,570310977620896276677676762628078194881195053031600523493630422849022049644340050514601632316095191398410717770481427944680780,11530437208921860366061925037447258861547052711260179754221687929823917905238506654396530846961025304449702611405166663675965959826652254726365069258170412367,4763516015966881798298381369133787682302400834626438697759816863834308018419502089513937166239263625251546928542381790808988822866,1047492174452152746676992827069738146717406825956870315729743359415254757812926992723648849021283151775185212910933,20742921001394185155841065076825400522470960877794590170445001580803318595280047424840612975788172778147617979764816587369815,38268756061113611415125575349718439426470140661003736572454523296514278835132716264739329257547000297474879118603507248723424893316444,3005544026357473566374923560544366648733021,8497326630348435670085160400566917093360130526309365046281632595856845552478206859899670041902742683233882914510974438,11419293827322253756734044224352856773872561639,69618121758313788725071314897238036199274784882725645815064956614085594860362961097610786108843137411981553990038836063725,94759164720668529921991928896379783022907622344494540375895664249019552749173868283320262663943730163473580293141542052282416210495899070607648099542168867286527]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 296180703864394167773996769035294895575806203820638829484688120590760555506488968152613593480529302133475647550874717215985669125572377382634914112670961814048599883721302096555915114087271801373666893777765986442956905470757870962382814908296576958855186087493703899575324758589831918264482866647300649749629761857640484420176046369284957684066882595645934380757953786287693598706131398924651925141509455484857864437570112581452185589710844905478261345289226812077409589806359889768394588843638301169689732604448075533238370064384793989294894347550191933039652179526162147861798545142446723397371477951502995929638383728618898196172780822704165824847726230692279734868323307688041320665433738157007003170826681002755834383259546397906381835286633361974817078585006187853024289036822646427949215487402728554055345835060701081081475644475422430443286149531191207444712494679244930386935930096384622875057358890345071492407282165532621860504499297512132002784677517225090186697670258932019526121260476954594240638188891778230195960375322587720040048229698416984147843731920047045102521173858248797995110627775427622480944586382964332871450527027879246440502304862993461209396435677822886042801132203529478997627843671540814931247357385756732574395724070598712833985297475700841072178655594262672491207333570582327228388012247356954012038498905196242867666390414015264080990478443142093858778919713316406352049896586041246160065379718126681415595534810488972200247526853714756868762008608053606353053154416279139900909316363384125847421451946713634100765455902966138909136977134552735328354508876825701386397717528106773244571289519018796988394384062562748728681610374975000439818718851755718427391627447573580800929444906126983370536521775374493860083854336927657742323566991475375362494204847721127495680358508907534580215317025305047046477532206102011495004667511991542937083456313331189810259301884698314851766141505642169671793102795880377483263121580208632509179254323835892587992446971708752415029759324820586121538286575660462075770648086171247919192120939561610582006070933874669516374018824090835095109794461709257689188206852533001007214397767372841760764773562690041351578651088434278644415547229309666970005659202143092043340935127930609814608904853578749349790241795560704166396160800632373594167714336794523541571970217742277701509362436306801823484606967803234968203410594125907156664418733980061627868571251802811331442416986825879066485318127322020530520324753097148324261841036835521812790688200675893230213957546888189908965337392724861534682202470898480984456622000103019831744081791104107090341357002711208974364097271961858608998315451028040582069196213398024968415979266858802909845460091345140148548832659957308465231020321762769902932534011012164870513753526859417062441219321484665091715117353510007490617248530102865455005290624538288729183283113558883189426475388214055184230085495557101119185313774706625781716687900586770408907669539407452352554348691111111125633847123743300503920930402781732590970221530805871985284958786310195801225532424055514289612263452326310434005083922359019850825720559486117260916)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [562238000335169267364405779443739674609158078261752485384455120241361662276447945984392626295390427262827]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 364 s15 11776 (Replay.Compact.unpack 364 11776 848455467306588106286975231077619323481070281789109917688675300662065985575450815411689513920209371552245522838253775971665098232409045213621517180676233695384916236335063220513358705591557795599519812084792684864884180690615443999686590692022260822206232354305178390292863857069768158461016188316611366663036487569077740903728942005892457429801043366901997365718915314211810631012770937192872309631323646363586098111318534825590826673762746481739141279827814369704971588539629443469685337584277405922980331431769717194331274038099363347134803381690638068369138028153121743788079500548020246457657043851771277680636582233569799432465932578468815034907829496411019556884063666149014779819878677295636232826114695485673419222287336190241982327872677429341817740998820827353175739495336329745316517844487413903259900409217639855954139623437655343754610189465940930369411962486071354408239611752410910375294011780118758497980094838428915318850133063661213484663297141965463708235146465589861713861459342222304397949054925473663592901977297274612601986751109848677986468656044998868633252964474016186821518784763544267315259446754535522376140520431695933509501063110508614543136279818520522863086878102746787966337749793385092235227185527738225932410120137060217047763595662762682086584433789680824067141921588374574761783656337552128703821247736214565374605053428777131068014228961117828190071437004324416146715042772293802118997189690336243060196365123855205959852232738462277441206869648956254887946886166120743948482467977536599423678504504064766328753394177455160048209214218534645182673998927222755054475474495966840419147267076890891659612620181479533604968509254093230660280886990287403479889834268391630036659419098494053550234296221710409695230825333026365492149761988290295665333352292560513430934983322998725001180764093469971628604251504201583550914112216791223445995148486423948817111816324018913062336765284065558658678189387437705282183959776112840493070274050222553936697971187753420161084004329737578671232555851101522533)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155595863495580984673691374286293569882715882556691876676200 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12139
  rw [show get s16 12139 = 3618503004345730155595863495580984673691374286293569882715882556691876676200 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155595863495580984673691374286293569882715882556691876676200)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b69 : f 69 = false)
    (b72 : f 72 = true)
    (b73 : f 73 = false)
    (b77 : f 77 = true)
    (b78 : f 78 = true)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b90 : f 90 = true)
    (b94 : f 94 = false)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155595863495580984673691374286293569882715882556691876676200 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155595863495580984673691374286293569882715882556691876676200 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=138 ∨ z.val=145 ∨ z.val=146 ∨ z.val=155 ∨ z.val=157 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=188 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b20,b22,b26,b32,b49,b51,b61,b65,b69,b72,b73,b77,b78,b86,b87,b90,b94,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
    exact eq.mpr (j4.mpr trivial)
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
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b73 : plus l z d 73 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
    exact eq.mpr (j6.mpr trivial)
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
    exact eq.mpr (j10.mpr trivial)
  have b90 : plus l z d 90 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 1) (portPin (p:=z) (d:=d) (t:=l) hp 25 1 ins (by decide))
  have b94 : plus l z d 94 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 94 = true ↔ (∃ i,(z i).2.val=29 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 29 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b20 b22 b26 b32 b49 b51 b61 b65 b69 b72 b73 b77 b78 b86 b87 b90 b94 b102 b113 b125
