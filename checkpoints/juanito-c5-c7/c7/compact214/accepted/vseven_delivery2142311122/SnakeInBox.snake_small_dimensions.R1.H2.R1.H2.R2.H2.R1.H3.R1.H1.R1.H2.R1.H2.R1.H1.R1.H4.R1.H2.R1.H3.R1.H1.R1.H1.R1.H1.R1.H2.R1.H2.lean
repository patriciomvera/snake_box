import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 822053844696854088489839919116)) (leaf 441898509007)) (.fork (leaf 54860307) (leaf 95111849844781))) (.fork (.fork (leaf 4473257) (leaf 478275953455)) (.fork (leaf 57285435) (leaf 132506789159081)))) (.fork (.fork (.fork (.fork (leaf 4309329) (leaf 1188499817268455151218130681952)) (leaf 463241732871)) (.fork (leaf 56138415) (leaf 123709085524113))) (.fork (.fork (leaf 5218508) (leaf 67626072629275)) (.fork (leaf 46574649350) (leaf 138005018534011))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 1000319630567095617528907464724)) (leaf 454382281457)) (.fork (leaf 55581291) (leaf 102814740275227))) (.fork (.fork (leaf 4522457) (leaf 44535523156043)) (.fork (leaf 58384669) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 4424185) (leaf 470624609051)) (.fork (leaf 56711925) (leaf 128108474425541))) (.fork (.fork (leaf 54139323) (leaf 70927023824959)) (.fork (leaf 52212482138) (leaf 139105067229307))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩,(incC true 15 31 8 (by decide +kernel))⟩,⟨(monoC true 16 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 935920755438411884356153589818)) (leaf 451160662759)) (.fork (leaf 55220799) (leaf 97318390243373))) (.fork (.fork (leaf 4489713) (leaf 35736342732825)) (.fork (leaf 57842559) (leaf 133606435217507)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 1247920940039696207939779362936)) (leaf 466194883345)) (.fork (leaf 56367819) (leaf 124806583574659))) (.fork (.fork (leaf 53746059) (leaf 70926889525313)) (.fork (leaf 50064736314) (leaf 139104396091565))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 1059748007188411278803332268172)) (leaf 457335431929)) (.fork (leaf 55810695) (leaf 114912724033677))) (.fork (.fork (leaf 4563499) (leaf 56630687948871)) (.fork (leaf 39192829977) (leaf 137997233135739)))) (.fork (.fork (.fork (leaf 4440541) (leaf 473711993635)) (.fork (leaf 57056031) (leaf 131403384938543))) (.fork (.fork (leaf 54499815) (leaf 85216110829595)) (.fork (leaf 54628696190) (leaf 140204578791547))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 841863303177095435342177665044)) (leaf 443375084243)) (.fork (leaf 55040553) (leaf 96217938927759))) (.fork (.fork (leaf 4489617) (leaf 13745036271621)) (.fork (leaf 57629541) (leaf 132507191877839)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 1193447346517305449837751713954)) (leaf 464718308107)) (.fork (leaf 56302275) (leaf 124801751244899))) (.fork (.fork (leaf 53401953) (leaf 68723570810925)) (.fork (leaf 48051224604) (leaf 139103053717709))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1049828770395719859609753681960)) (leaf 455724622579)) (.fork (leaf 55646835) (leaf 103916265447477))) (.fork (.fork (leaf 4538755) (leaf 48934106603545)) (.fork (leaf 58384725) (leaf 137997098901563)))) (.fork (.fork (.fork (leaf 4440469) (leaf 472101184289)) (.fork (leaf 56892171) (leaf 130303738880045))) (.fork (.fork (leaf 54319569) (leaf 72019286728707)) (.fork (leaf 53689057392) (leaf 140204444672183))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 955748349207967563039883952259)) (leaf 452771472107)) (.fork (leaf 55401045) (leaf 99517413531813))) (.fork (.fork (leaf 4506025) (leaf 35738221977645)) (.fork (leaf 58186665) (leaf 136903762026697)))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 1252872095844639916863203786938)) (leaf 467671458581)) (.fork (leaf 56531679) (leaf 125909316427875))) (.fork (.fork (leaf 53942691) (leaf 70926889607285)) (.fork (leaf 51272843340) (leaf 139105066770555))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 1129071441495703231432567619656)) (leaf 461630923525)) (.fork (leaf 55974555) (leaf 120409073868827))) (.fork (.fork (leaf 5014111) (leaf 62129722466349)) (.fork (leaf 42951385169) (leaf 138004481400955)))) (.fork (.fork (.fork (leaf 4456873) (leaf 475322802985)) (.fork (leaf 57219891) (leaf 132505178579089))) (.fork (.fork (leaf 54680061) (leaf 85222151577731)) (.fork (leaf 437603017411) (leaf 703197093815532109814848192524))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 25 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 822053845287203943693542785036)) (leaf 442166977231)) (.fork (leaf 54893079) (leaf 95118829920301))) (.fork (.fork (leaf 4473289) (leaf 7147429601283)) (.fork (leaf 57465681) (leaf 132507057627309)))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 1188499817268455153417690808416)) (leaf 464449839883)) (.fork (leaf 56171187) (leaf 123709622460617))) (.fork (.fork (leaf 53205321) (leaf 67626206978075)) (.fork (leaf 47245819920) (leaf 138005287166179))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 1030033819615609698666218192928)) (leaf 455456154355)) (.fork (leaf 55614063) (leaf 103915459813421))) (.fork (.fork (leaf 4522493) (leaf 48929945346057)) (.fork (leaf 58384705) (leaf 136905641205941)))) (.fork (.fork (.fork (leaf 4432411) (leaf 470893077275)) (.fork (leaf 56859399) (leaf 129207851573347))) (.fork (.fork (leaf 54172095) (leaf 70927023825015)) (.fork (leaf 52883652708) (leaf 140202833862815))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 950815326183454880137596502080)) (leaf 452503003883)) (.fork (leaf 55253571) (leaf 97318524526761))) (.fork (.fork (leaf 4489725) (leaf 35737416622125)) (.fork (leaf 58022805) (leaf 134705544192197)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 1247920940039705221737177612408)) (leaf 467402990357)) (.fork (leaf 56498907) (leaf 124807926014083))) (.fork (.fork (leaf 53778831) (leaf 70926889607261)) (.fork (leaf 50601672770) (leaf 139104933028021))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 1119166712108040132263515553860)) (leaf 458812007165)) (.fork (leaf 55941783) (leaf 120406926319643))) (.fork (.fork (leaf 4972718) (leaf 62126769446957)) (.fork (leaf 40132468775) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 4440573) (leaf 473980461859)) (.fork (leaf 57088803) (leaf 132503030833321))) (.fork (.fork (leaf 54532587) (leaf 85218258313243)) (.fork (leaf 435992208065) (leaf 140204578889967))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 846815668756404478836625424406)) (leaf 443643552467)) (.fork (leaf 55073325) (leaf 97318389293101))) (.fork (.fork (leaf 4489633) (leaf 29140078338053)) (.fork (leaf 57662313) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 1228113899115946189564484649072)) (leaf 465926415121)) (.fork (leaf 56335047) (leaf 124805778268291))) (.fork (.fork (leaf 53582199) (leaf 70926084087873)) (.fork (leaf 48453926946) (leaf 139104127393965))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 1049843277800703140339202981928)) (leaf 457066963705)) (.fork (leaf 55777923) (leaf 107213323526147))) (.fork (.fork (leaf 4555177) (leaf 53330676293657)) (.fork (leaf 58399683) (leaf 137997233119291)))) (.fork (.fork (.fork (leaf 4440501) (leaf 472369652513)) (.fork (leaf 56924943) (leaf 130304812884013))) (.fork (.fork (leaf 54352341) (leaf 85214231765019)) (.fork (leaf 54225993848) (leaf 140204578398331))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 990414902064898750246514917392)) (leaf 454113813233)) (.fork (leaf 55433817) (leaf 101717107974313))) (.fork (.fork (leaf 4506085) (leaf 37933755179011)) (.fork (leaf 58219437) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 4424165) (leaf 470356140827)) (.fork (leaf 56679153) (leaf 127008827564131))) (.fork (.fork (leaf 53975463) (leaf 70927023743041)) (.fork (leaf 51809779796) (leaf 139105067163771))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 1168683104938148213610415063128)) (leaf 462973264647)) (.fork (leaf 56007327) (leaf 121510062301261))) (.fork (.fork (leaf 5021876) (leaf 67624059232283)) (.fork (leaf 43756789853) (leaf 138004616012003)))) (.fork (.fork (.fork (leaf 4465183) (leaf 476799378221)) (.fork (leaf 57252663) (leaf 132506252353681))) (.fork (.fork (leaf 54712833) (leaf 88521357615247)) (.fork (leaf 440556167885) (leaf 792339655980340863884071403552))))) :=
  ⟨⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 822053845287203942044074016780)) (leaf 442032743119)) (.fork (leaf 54876693) (leaf 95115071070253))) (.fork (.fork (leaf 4473269) (leaf 478410187567)) (.fork (leaf 57449295) (leaf 132506789388457)))) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 1188499817268455153417153937504)) (leaf 464315605771)) (.fork (leaf 56154801) (leaf 123709085556937))) (.fork (.fork (leaf 52822711) (leaf 67626072694811)) (.fork (leaf 46843117578) (leaf 138005152948451))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 1015176725534081272640691126410)) (leaf 455321920243)) (.fork (leaf 55597677) (leaf 102815008776219))) (.fork (.fork (leaf 4522489) (leaf 47832447000599)) (.fork (leaf 58384685) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 4424189) (leaf 470758843163)) (.fork (leaf 56728311) (leaf 129207851311203))) (.fork (.fork (leaf 54155709) (leaf 70927023824991)) (.fork (leaf 52615184480) (leaf 139105067245789))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 950815326183454880137596371008)) (leaf 452368769771)) (.fork (leaf 55237185) (leaf 97318390276241))) (.fork (.fork (leaf 4489723) (leaf 35736342749209)) (.fork (leaf 58006419) (leaf 134702591025205)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 1247920940039705215139034103928)) (leaf 466329117457)) (.fork (leaf 56482521) (leaf 124807791796355))) (.fork (.fork (leaf 53762445) (leaf 70926889525345)) (.fork (leaf 50467438656) (leaf 139104664461493))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 1079557465668652625655670014100)) (leaf 458677773053)) (.fork (leaf 55827081) (leaf 114912724066449))) (.fork (.fork (leaf 4972590) (leaf 62125695688749)) (.fork (leaf 39729766433) (leaf 138001394393243)))) (.fork (.fork (.fork (leaf 4440549) (leaf 473846227747)) (.fork (leaf 57072417) (leaf 131403384971431))) (.fork (.fork (leaf 54516201) (leaf 85218258296859)) (.fork (leaf 434381398715) (leaf 140204578857083))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 841863304062557166928214392852)) (leaf 443509318355)) (.fork (leaf 55056939) (leaf 96218744414255))) (.fork (.fork (leaf 4489627) (leaf 18143619768329)) (.fork (leaf 57645927) (leaf 133605897822307)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 1198399711211152762293703704676)) (leaf 464852542219)) (.fork (leaf 56318661) (leaf 124802288115811))) (.fork (.fork (leaf 53565813) (leaf 70926083956785)) (.fork (leaf 48185458718) (leaf 139103322218701))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [64, 40, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 1049843277505555235159850156072)) (leaf 455858856691)) (.fork (leaf 55761537) (leaf 107212249784323))) (.fork (.fork (leaf 4538825) (leaf 53328528777241)) (.fork (leaf 58384727) (leaf 137997098901595)))) (.fork (.fork (.fork (leaf 4440493) (leaf 472235418401)) (.fork (leaf 56908557) (leaf 130304007577645))) (.fork (.fork (leaf 54335955) (leaf 72020360470531)) (.fork (leaf 53823291506) (leaf 140204444672215))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 42 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 990414902064831194602836918288)) (leaf 453979579121)) (.fork (leaf 55417431) (leaf 101716972740661))) (.fork (.fork (leaf 4506029) (leaf 35738356146207)) (.fork (leaf 58203051) (leaf 136904298930377)))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 1257824460501553204927940493436)) (leaf 467805692693)) (.fork (leaf 56548065) (leaf 125909316690019))) (.fork (.fork (leaf 53959077) (leaf 70927023611969)) (.fork (leaf 51407077454) (leaf 139105067032699))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 1129071441495734758279226654792)) (leaf 461765157637)) (.fork (leaf 55990941) (leaf 121509793800269))) (.fork (.fork (leaf 5021748) (leaf 67623924883483)) (.fork (leaf 43488321625) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 4456945) (leaf 475457037097)) (.fork (leaf 57236277) (leaf 132505178579145))) (.fork (.fork (leaf 54696447) (leaf 87421577486363)) (.fork (leaf 440421933773) (leaf 742796666782183246296282071052))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 831958574674898568059919335440)) (leaf 442301211343)) (.fork (leaf 55024167) (leaf 96211495673899))) (.fork (.fork (leaf 4473317) (leaf 11545476112387)) (.fork (leaf 57613155) (leaf 132507057823917)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 1188499817268455153417691201632)) (leaf 464584073995)) (.fork (leaf 56187573) (leaf 123709890961617))) (.fork (.fork (leaf 53385567) (leaf 67626341195803)) (.fork (leaf 47380054034) (leaf 139100905971885))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(incC true 7 14 6 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 1044890913106887354177939357734)) (leaf 455590388467)) (.fork (leaf 55630449) (leaf 103915728511021))) (.fork (.fork (leaf 4530727) (leaf 48930482233353)) (.fork (leaf 58384717) (leaf 136905775325399)))) (.fork (.fork (.fork (leaf 4440451) (leaf 471966950177)) (.fork (leaf 56875785) (leaf 129207986053219))) (.fork (.fork (leaf 54303183) (leaf 72018749857795)) (.fork (leaf 53286355050) (leaf 140203907735727))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 950815326183454880137596502112)) (leaf 452637237995)) (.fork (leaf 55384659) (leaf 98416693764227))) (.fork (.fork (leaf 4497955) (leaf 35737953542169)) (.fork (leaf 58039191) (leaf 136901614280873)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 1247920940039705221737177874552)) (leaf 467537224469)) (.fork (leaf 56515293) (leaf 125907840344261))) (.fork (.fork (leaf 53926305) (leaf 70926889607277)) (.fork (leaf 51004375112) (leaf 139105066262651))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 1129071441200555326253214793800)) (leaf 460020114175)) (.fork (leaf 55958169) (leaf 120407194820635))) (.fork (.fork (leaf 5014110) (leaf 62128917192781)) (.fork (leaf 42686259806) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 4456871) (leaf 475188568873)) (.fork (leaf 57105189) (leaf 132505178546321))) (.fork (.fork (leaf 54663675) (leaf 85218258542619)) (.fork (leaf 437468783299) (leaf 140204713140347))))) :=
  ⟨⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 846815668756404478836625522710)) (leaf 443777786579)) (.fork (leaf 55204413) (leaf 97318390046765))) (.fork (.fork (leaf 4489697) (leaf 33538661785629)) (.fork (leaf 57826173) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 1228113899115955198964373258352)) (leaf 466060649233)) (.fork (leaf 56351433) (leaf 124806046703747))) (.fork (.fork (leaf 53598585) (leaf 70926889394241)) (.fork (leaf 49796268086) (leaf 139104127590573))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 1049843277800734667185862017064)) (leaf 457201197817)) (.fork (leaf 55794309) (leaf 112711552868493))) (.fork (.fork (leaf 4555235) (leaf 53332555702301)) (.fork (leaf 38118957065) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 4440517) (leaf 473577759523)) (.fork (leaf 57039645) (leaf 130307497500845))) (.fork (.fork (leaf 54483429) (leaf 85216110813211)) (.fork (leaf 54494462076) (leaf 140204578660475))))) :=
  ⟨⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 990414902064898750246649135120)) (leaf 454248047345)) (.fork (leaf 55450203) (leaf 102814739554331))) (.fork (.fork (leaf 4522421) (leaf 40133852209157)) (.fork (leaf 58383297) (leaf 136904835899561)))) (.fork (.fork (.fork (leaf 4424177) (leaf 470490374939)) (.fork (leaf 56695539) (leaf 128108474212521))) (.fork (.fork (leaf 54122937) (leaf 70927023743073)) (.fork (leaf 51944013910) (leaf 139105067180253))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 1178586625400023222798062420060)) (leaf 463107498759)) (.fork (leaf 56122029) (leaf 123705863954577))) (.fork (.fork (leaf 5218380) (leaf 67624193450011)) (.fork (leaf 45501833335) (leaf 138005018271867)))) (.fork (.fork (.fork (leaf 4473219) (leaf 476933612333)) (.fork (leaf 57269049) (leaf 132506252353737))) (.fork (.fork (leaf 54843921) (leaf 89620063739907)) (.fork (leaf 440690401997) (leaf 822024830477183337389646970892))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 822053844696854088489839919116)) (leaf 441898509007)) (.fork (leaf 54860307) (leaf 95111849844781))) (.fork (.fork (leaf 4473257) (leaf 478275953455)) (.fork (leaf 57285435) (leaf 132506789159081)))) (.fork (.fork (.fork (.fork (leaf 4309329) (leaf 1188499817268455151218130681952)) (leaf 463241732871)) (.fork (leaf 56138415) (leaf 123709085524113))) (.fork (.fork (leaf 5218508) (leaf 67626072629275)) (.fork (leaf 46574649350) (leaf 138005018534011))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 1000319630567095617528907464724)) (leaf 454382281457)) (.fork (leaf 55581291) (leaf 102814740275227))) (.fork (.fork (leaf 4522457) (leaf 44535523156043)) (.fork (leaf 58384669) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 4424185) (leaf 470624609051)) (.fork (leaf 56711925) (leaf 128108474425541))) (.fork (.fork (leaf 54139323) (leaf 70927023824959)) (.fork (leaf 52212482138) (leaf 139105067229307)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 935920755438411884356153589818)) (leaf 451160662759)) (.fork (leaf 55220799) (leaf 97318390243373))) (.fork (.fork (leaf 4489713) (leaf 35736342732825)) (.fork (leaf 57842559) (leaf 133606435217507)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 1247920940039696207939779362936)) (leaf 466194883345)) (.fork (leaf 56367819) (leaf 124806583574659))) (.fork (.fork (leaf 53746059) (leaf 70926889525313)) (.fork (leaf 50064736314) (leaf 139104396091565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 1059748007188411278803332268172)) (leaf 457335431929)) (.fork (leaf 55810695) (leaf 114912724033677))) (.fork (.fork (leaf 4563499) (leaf 56630687948871)) (.fork (leaf 39192829977) (leaf 137997233135739)))) (.fork (.fork (.fork (leaf 4440541) (leaf 473711993635)) (.fork (leaf 57056031) (leaf 131403384938543))) (.fork (.fork (leaf 54499815) (leaf 85216110829595)) (.fork (leaf 54628696190) (leaf 140204578791547))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 841863303177095435342177665044)) (leaf 443375084243)) (.fork (leaf 55040553) (leaf 96217938927759))) (.fork (.fork (leaf 4489617) (leaf 13745036271621)) (.fork (leaf 57629541) (leaf 132507191877839)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 1193447346517305449837751713954)) (leaf 464718308107)) (.fork (leaf 56302275) (leaf 124801751244899))) (.fork (.fork (leaf 53401953) (leaf 68723570810925)) (.fork (leaf 48051224604) (leaf 139103053717709))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1049828770395719859609753681960)) (leaf 455724622579)) (.fork (leaf 55646835) (leaf 103916265447477))) (.fork (.fork (leaf 4538755) (leaf 48934106603545)) (.fork (leaf 58384725) (leaf 137997098901563)))) (.fork (.fork (.fork (leaf 4440469) (leaf 472101184289)) (.fork (leaf 56892171) (leaf 130303738880045))) (.fork (.fork (leaf 54319569) (leaf 72019286728707)) (.fork (leaf 53689057392) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 955748349207967563039883952259)) (leaf 452771472107)) (.fork (leaf 55401045) (leaf 99517413531813))) (.fork (.fork (leaf 4506025) (leaf 35738221977645)) (.fork (leaf 58186665) (leaf 136903762026697)))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 1252872095844639916863203786938)) (leaf 467671458581)) (.fork (leaf 56531679) (leaf 125909316427875))) (.fork (.fork (leaf 53942691) (leaf 70926889607285)) (.fork (leaf 51272843340) (leaf 139105066770555))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 1129071441495703231432567619656)) (leaf 461630923525)) (.fork (leaf 55974555) (leaf 120409073868827))) (.fork (.fork (leaf 5014111) (leaf 62129722466349)) (.fork (leaf 42951385169) (leaf 138004481400955)))) (.fork (.fork (.fork (leaf 4456873) (leaf 475322802985)) (.fork (leaf 57219891) (leaf 132505178579089))) (.fork (.fork (leaf 54680061) (leaf 85222151577731)) (.fork (leaf 437603017411) (leaf 703197093815532109814848192524)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 822053845287203943693542785036)) (leaf 442166977231)) (.fork (leaf 54893079) (leaf 95118829920301))) (.fork (.fork (leaf 4473289) (leaf 7147429601283)) (.fork (leaf 57465681) (leaf 132507057627309)))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 1188499817268455153417690808416)) (leaf 464449839883)) (.fork (leaf 56171187) (leaf 123709622460617))) (.fork (.fork (leaf 53205321) (leaf 67626206978075)) (.fork (leaf 47245819920) (leaf 138005287166179))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 1030033819615609698666218192928)) (leaf 455456154355)) (.fork (leaf 55614063) (leaf 103915459813421))) (.fork (.fork (leaf 4522493) (leaf 48929945346057)) (.fork (leaf 58384705) (leaf 136905641205941)))) (.fork (.fork (.fork (leaf 4432411) (leaf 470893077275)) (.fork (leaf 56859399) (leaf 129207851573347))) (.fork (.fork (leaf 54172095) (leaf 70927023825015)) (.fork (leaf 52883652708) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 950815326183454880137596502080)) (leaf 452503003883)) (.fork (leaf 55253571) (leaf 97318524526761))) (.fork (.fork (leaf 4489725) (leaf 35737416622125)) (.fork (leaf 58022805) (leaf 134705544192197)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 1247920940039705221737177612408)) (leaf 467402990357)) (.fork (leaf 56498907) (leaf 124807926014083))) (.fork (.fork (leaf 53778831) (leaf 70926889607261)) (.fork (leaf 50601672770) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 1119166712108040132263515553860)) (leaf 458812007165)) (.fork (leaf 55941783) (leaf 120406926319643))) (.fork (.fork (leaf 4972718) (leaf 62126769446957)) (.fork (leaf 40132468775) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 4440573) (leaf 473980461859)) (.fork (leaf 57088803) (leaf 132503030833321))) (.fork (.fork (leaf 54532587) (leaf 85218258313243)) (.fork (leaf 435992208065) (leaf 140204578889967))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 846815668756404478836625424406)) (leaf 443643552467)) (.fork (leaf 55073325) (leaf 97318389293101))) (.fork (.fork (leaf 4489633) (leaf 29140078338053)) (.fork (leaf 57662313) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 1228113899115946189564484649072)) (leaf 465926415121)) (.fork (leaf 56335047) (leaf 124805778268291))) (.fork (.fork (leaf 53582199) (leaf 70926084087873)) (.fork (leaf 48453926946) (leaf 139104127393965))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 1049843277800703140339202981928)) (leaf 457066963705)) (.fork (leaf 55777923) (leaf 107213323526147))) (.fork (.fork (leaf 4555177) (leaf 53330676293657)) (.fork (leaf 58399683) (leaf 137997233119291)))) (.fork (.fork (.fork (leaf 4440501) (leaf 472369652513)) (.fork (leaf 56924943) (leaf 130304812884013))) (.fork (.fork (leaf 54352341) (leaf 85214231765019)) (.fork (leaf 54225993848) (leaf 140204578398331)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 990414902064898750246514917392)) (leaf 454113813233)) (.fork (leaf 55433817) (leaf 101717107974313))) (.fork (.fork (leaf 4506085) (leaf 37933755179011)) (.fork (leaf 58219437) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 4424165) (leaf 470356140827)) (.fork (leaf 56679153) (leaf 127008827564131))) (.fork (.fork (leaf 53975463) (leaf 70927023743041)) (.fork (leaf 51809779796) (leaf 139105067163771))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 1168683104938148213610415063128)) (leaf 462973264647)) (.fork (leaf 56007327) (leaf 121510062301261))) (.fork (.fork (leaf 5021876) (leaf 67624059232283)) (.fork (leaf 43756789853) (leaf 138004616012003)))) (.fork (.fork (.fork (leaf 4465183) (leaf 476799378221)) (.fork (leaf 57252663) (leaf 132506252353681))) (.fork (.fork (leaf 54712833) (leaf 88521357615247)) (.fork (leaf 440556167885) (leaf 792339655980340863884071403552))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 822053845287203942044074016780)) (leaf 442032743119)) (.fork (leaf 54876693) (leaf 95115071070253))) (.fork (.fork (leaf 4473269) (leaf 478410187567)) (.fork (leaf 57449295) (leaf 132506789388457)))) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 1188499817268455153417153937504)) (leaf 464315605771)) (.fork (leaf 56154801) (leaf 123709085556937))) (.fork (.fork (leaf 52822711) (leaf 67626072694811)) (.fork (leaf 46843117578) (leaf 138005152948451))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 1015176725534081272640691126410)) (leaf 455321920243)) (.fork (leaf 55597677) (leaf 102815008776219))) (.fork (.fork (leaf 4522489) (leaf 47832447000599)) (.fork (leaf 58384685) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 4424189) (leaf 470758843163)) (.fork (leaf 56728311) (leaf 129207851311203))) (.fork (.fork (leaf 54155709) (leaf 70927023824991)) (.fork (leaf 52615184480) (leaf 139105067245789)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 950815326183454880137596371008)) (leaf 452368769771)) (.fork (leaf 55237185) (leaf 97318390276241))) (.fork (.fork (leaf 4489723) (leaf 35736342749209)) (.fork (leaf 58006419) (leaf 134702591025205)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 1247920940039705215139034103928)) (leaf 466329117457)) (.fork (leaf 56482521) (leaf 124807791796355))) (.fork (.fork (leaf 53762445) (leaf 70926889525345)) (.fork (leaf 50467438656) (leaf 139104664461493))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 1079557465668652625655670014100)) (leaf 458677773053)) (.fork (leaf 55827081) (leaf 114912724066449))) (.fork (.fork (leaf 4972590) (leaf 62125695688749)) (.fork (leaf 39729766433) (leaf 138001394393243)))) (.fork (.fork (.fork (leaf 4440549) (leaf 473846227747)) (.fork (leaf 57072417) (leaf 131403384971431))) (.fork (.fork (leaf 54516201) (leaf 85218258296859)) (.fork (leaf 434381398715) (leaf 140204578857083))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 841863304062557166928214392852)) (leaf 443509318355)) (.fork (leaf 55056939) (leaf 96218744414255))) (.fork (.fork (leaf 4489627) (leaf 18143619768329)) (.fork (leaf 57645927) (leaf 133605897822307)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 1198399711211152762293703704676)) (leaf 464852542219)) (.fork (leaf 56318661) (leaf 124802288115811))) (.fork (.fork (leaf 53565813) (leaf 70926083956785)) (.fork (leaf 48185458718) (leaf 139103322218701))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 1049843277505555235159850156072)) (leaf 455858856691)) (.fork (leaf 55761537) (leaf 107212249784323))) (.fork (.fork (leaf 4538825) (leaf 53328528777241)) (.fork (leaf 58384727) (leaf 137997098901595)))) (.fork (.fork (.fork (leaf 4440493) (leaf 472235418401)) (.fork (leaf 56908557) (leaf 130304007577645))) (.fork (.fork (leaf 54335955) (leaf 72020360470531)) (.fork (leaf 53823291506) (leaf 140204444672215)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 990414902064831194602836918288)) (leaf 453979579121)) (.fork (leaf 55417431) (leaf 101716972740661))) (.fork (.fork (leaf 4506029) (leaf 35738356146207)) (.fork (leaf 58203051) (leaf 136904298930377)))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 1257824460501553204927940493436)) (leaf 467805692693)) (.fork (leaf 56548065) (leaf 125909316690019))) (.fork (.fork (leaf 53959077) (leaf 70927023611969)) (.fork (leaf 51407077454) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 1129071441495734758279226654792)) (leaf 461765157637)) (.fork (leaf 55990941) (leaf 121509793800269))) (.fork (.fork (leaf 5021748) (leaf 67623924883483)) (.fork (leaf 43488321625) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 4456945) (leaf 475457037097)) (.fork (leaf 57236277) (leaf 132505178579145))) (.fork (.fork (leaf 54696447) (leaf 87421577486363)) (.fork (leaf 440421933773) (leaf 742796666782183246296282071052)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 831958574674898568059919335440)) (leaf 442301211343)) (.fork (leaf 55024167) (leaf 96211495673899))) (.fork (.fork (leaf 4473317) (leaf 11545476112387)) (.fork (leaf 57613155) (leaf 132507057823917)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 1188499817268455153417691201632)) (leaf 464584073995)) (.fork (leaf 56187573) (leaf 123709890961617))) (.fork (.fork (leaf 53385567) (leaf 67626341195803)) (.fork (leaf 47380054034) (leaf 139100905971885))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 1044890913106887354177939357734)) (leaf 455590388467)) (.fork (leaf 55630449) (leaf 103915728511021))) (.fork (.fork (leaf 4530727) (leaf 48930482233353)) (.fork (leaf 58384717) (leaf 136905775325399)))) (.fork (.fork (.fork (leaf 4440451) (leaf 471966950177)) (.fork (leaf 56875785) (leaf 129207986053219))) (.fork (.fork (leaf 54303183) (leaf 72018749857795)) (.fork (leaf 53286355050) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 950815326183454880137596502112)) (leaf 452637237995)) (.fork (leaf 55384659) (leaf 98416693764227))) (.fork (.fork (leaf 4497955) (leaf 35737953542169)) (.fork (leaf 58039191) (leaf 136901614280873)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 1247920940039705221737177874552)) (leaf 467537224469)) (.fork (leaf 56515293) (leaf 125907840344261))) (.fork (.fork (leaf 53926305) (leaf 70926889607277)) (.fork (leaf 51004375112) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 1129071441200555326253214793800)) (leaf 460020114175)) (.fork (leaf 55958169) (leaf 120407194820635))) (.fork (.fork (leaf 5014110) (leaf 62128917192781)) (.fork (leaf 42686259806) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 4456871) (leaf 475188568873)) (.fork (leaf 57105189) (leaf 132505178546321))) (.fork (.fork (leaf 54663675) (leaf 85218258542619)) (.fork (leaf 437468783299) (leaf 140204713140347))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 846815668756404478836625522710)) (leaf 443777786579)) (.fork (leaf 55204413) (leaf 97318390046765))) (.fork (.fork (leaf 4489697) (leaf 33538661785629)) (.fork (leaf 57826173) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 1228113899115955198964373258352)) (leaf 466060649233)) (.fork (leaf 56351433) (leaf 124806046703747))) (.fork (.fork (leaf 53598585) (leaf 70926889394241)) (.fork (leaf 49796268086) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 1049843277800734667185862017064)) (leaf 457201197817)) (.fork (leaf 55794309) (leaf 112711552868493))) (.fork (.fork (leaf 4555235) (leaf 53332555702301)) (.fork (leaf 38118957065) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 4440517) (leaf 473577759523)) (.fork (leaf 57039645) (leaf 130307497500845))) (.fork (.fork (leaf 54483429) (leaf 85216110813211)) (.fork (leaf 54494462076) (leaf 140204578660475)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 990414902064898750246649135120)) (leaf 454248047345)) (.fork (leaf 55450203) (leaf 102814739554331))) (.fork (.fork (leaf 4522421) (leaf 40133852209157)) (.fork (leaf 58383297) (leaf 136904835899561)))) (.fork (.fork (.fork (leaf 4424177) (leaf 470490374939)) (.fork (leaf 56695539) (leaf 128108474212521))) (.fork (.fork (leaf 54122937) (leaf 70927023743073)) (.fork (leaf 51944013910) (leaf 139105067180253))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 1178586625400023222798062420060)) (leaf 463107498759)) (.fork (leaf 56122029) (leaf 123705863954577))) (.fork (.fork (leaf 5218380) (leaf 67624193450011)) (.fork (leaf 45501833335) (leaf 138005018271867)))) (.fork (.fork (.fork (leaf 4473219) (leaf 476933612333)) (.fork (leaf 57269049) (leaf 132506252353737))) (.fork (.fork (leaf 54843921) (leaf 89620063739907)) (.fork (leaf 440690401997) (leaf 822024830477183337389646970892))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x70c0e280c303e607d406480cd05e60bd40e4846503f9118e2318159029e051409d813108ce11840f2446d8002002c001800f000e004c17382e905d60d241a581c1038607140f780c303e607d401381ad04fe0654236846f01ba0d6c1b2838d06560cb40f281e703d6071c0e6827303f208340c580cf01d6098c06a81ff01e605fc0e480fb04b20bcc081816908ba042a237c46f01c603ac07980fb0206042c089811b08d604bc09c8143029a055c0af846902cd11be000800b00120054001800f000e004c17382e905d60d241a581c1038607140f780c303e607d401381ad04fe065423683af075a118c0ac814f028a04ec0988127023e119c0f2846103aa0d941c6832b065a079c0f581c7039a09cc0fc820d0316033c075826301aa03cc0bf80fb04b2040c0b4810b0226046c22e846b041e04bc076813901ea050c07e814d020a055c08682470432078419c81d088bb000c00780dd040a11740ff81d10392085c176811d0396049419b812f03c204e4123814302ae0532230c009002a000c007800700260d241a581ef004e06b413f81950452047423081d1077e0ee419c81eb03ce0784139818b04c605fc12c8169048e055c0a68143027204bc113811b0226042c08180fb01e603ac07180dd08b91186000800b0006003c003801305ce0ba41758349069607040e181c503de030c0f981f5004e06b413f819508da038407480f101f204040848217042a042c08d8103044e03ec09780f3027203ac0a180e3041a053406e81cd02ae0d8c1c582ff03ce07ac0e3827303f2062c067826301aa07fc0bf82050392096417681690396091c19b81e088cf0004005800700260bac236835b06b2119c0ea81cd01ba1174114820d03a20474075821701e6042c08180fa88db00040058003001e0b9c17481c10386071406181f303ea032406680d301b6080c06a81fd019e07240fc82ed038e0bec0e5445d8002002c001800f05ce0ba40e081c3038a030c0f981f506420c8c0e381f9019e03540ff820503920bb40e544638002002c001800f000e004c17382e905d60d241a581c1038607140f780c303e607d401381ad04fe06540c8818d02c2118c0b481e704ca060422e81eb04e6062c131817f02ea09640b581e502c609241ad835902b607840ea81cd02a20cd419b8339028e071c0e8813d03f204cc067822b01aa047c10c810d020a03f407a80ed041e037410281ff03960bb40e444658002002c00480150006003c003801305d60d241a581ef004e06b413f81950322063423280e301d603cc07d81030216044c08d846b025e04e40a1814d02ae057c0b38469075e0eb4236816908c204c409d8145029e056423181e704ca060422e81eb04e6062c131817f02ea09640b581e502c609241ad835902b607840ea81cd02a20ce4107814703a203b409e80f5026603f41158105023e0864086445d80120054003801307820e3c0f081e50492096c0b5446180120054003801306920d2c0f78027035a09fc0ca846703ca09640bf846103ce098c0c5827303d60efc1c681d103aa085c114811c88c3002400a800700260ee41b281d103aa085c114811c88db00040058003001e0b9c17481c10386071406181f303ea0584123815903c2053c19a8337067205140e381cb03a204ec0fc8131019e049c0ff811f040e0864072810d01da041407e80f488d3000c007800700260d241a5846905ee11b40f2825702fa11840f5845d08de07440f3821706ca117c08e81d502d208a40b0813102b204ec0a7814488c3002400a800700260efc1c6846103a207540b4821702c204740ac8229029e04c40a2813a88df000400582eb03de009c0d6827f032a09cc22e818b03a2098c10b817f023a09640b4816102b2053c0a2813b0262049c114811f03aa0864196810d039a041410780fd01ea03b2236c0010016001c00982eb06920d2c0f78027035a09fc0ca8367071e0d6c1ac846703ce07ac0ea81cd026209cc107813b031603b40a2826301ea053c0bf80fd02b205d4082816102d604340b4816302e6056c0be815108ba051c0e8813d043204cc115811e88d3002400a800700260d241a581ef004e06b413f819508d205a40b9846102fa07ac139845f0316079c131826102fe06240ba825904e205ac0f2819308ce09f40988283027607c40a283ef029e0784124815888d3002400a800700260d241a581ef004e0584123846902b207840f3814f07de0f040a281f103d604ec141813104fa119c0c981e504e2095c0c4826102f911ae000800b05d60494113811d03aa0454196810d039a041410780fd01ea03b2234c009002a001c00983bb06ca07840ea8247044e055c097814d028604e2233c0010016001c00982eb06b60d640ea81cd0452083c08e80ed022a03d4086810501f91196000800b0006003c17382e90382070c0e280c303e607d406e820503fe072c06782fb03f2071a231c009002a001c009834b03de009c0d6827f032a0eec1c8836703c207ac0f2824904e605ac0c5825b030a0602230c009002a001c009834903de009c1f9838f072207c40f281e70506096413e817f0326098c0c7818a88bf002400a8007002607bc01383f106ce07c40f2828304b209f40bf8193030609c40c4445d801200540038013069207bc01383ed077207c40f3828304c209f40c4819304e1) (ReplayFast.packedGroup 1 0x800b0006003c17381c10386071406181f303ea0324066846705de0bc40e4846503f9119e233846d08c60752233c0010016000c00782e70382))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x1000000000000000000000001001044010000090000000040000000000010060 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000000000001001044010000090000000040000000000010060 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x511)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x2020220 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x11ce23981d103aa08a408e847c88ef002c001800f000e004c14f834b03de009c0d6827f032a04bc1168125044e075c10e81d503a60d4c1aa838d08e607ac17b827303c2062c122826302ce05fc12b825902fa093c130818904d609c413c81ed08ee0d041bb81e3059a07a223fc0010016000c00782e705d207040e180c303e6031406380cb08fe0bdc17782f103c207240e5824703f6080c0ab820d029a03ac0a180f3027203ec0978103024a042c08e8113022a046c0868227020a075407e832b01ea071c07681f7041e033410281fc88ff00040058009002a000c007800700260b9c174834b0382070c06181f3018a11cc0ea8229023a11f40e883ed077e0c840f581c708ea07dc0ab80cd029a034c0a1846d0272083409780eb044e03cc08d80fb0226042c081447d842a085c08d810b044e040c09780fb027203cc0a180eb029a08340ab80db08fa091c0f0446b8002002c001800f05ce07040e180c303e6031406380cb01b211ac0fd82ed039111f6000800b0006003c17382e90382070c06181f3018a031c06582f305ea07240fd81fd040603340e581f705f6071a239c0010016000c007800700260b9c174834b0382070c0f780c303e6031401381ad04fe06541a9835506b60e3419581e503d6071c13981f70316033413180d302fe036412c820b02d203a40b080f102b203e40a78101028a042409d84730646074410a811b024604b409b81410296055423e8271031209840be825702ce057c122815703c205341798143039204e40fe812f01b60494106811d01d6085c079810b020603ea23ec0010012000c142829d053e007c0f78027035a09fc0c9827904fa07b40cf81a708fa0494097822f027208cc0eb814308ee05340dc833302ae076412381e1058a0b04200447d8006003c14f811d043a085c0e9810b020603ec07980eb041a036c0fe81c905e60784122824702ce093c0ab8257029a05f40a18261027209ac11681d708ee0d041bb81e3059a07a223dc01500220a7c1898017035e11d422c847902ae01440f6814d00ca0e5c0a18055027210bc116839d03ad11ce0048015053e07bc013846d041a03ac07980fb0206042c089811b024604b409b8141029605540ae816504aa05ec12f818704de11cc0e883ed08ea055c0a68143027204bc116812503ae08740e9847903da11dc1a0837708f609c40c9827d050607c41d782db03c2078c127824488f70624134826103d205f41668257049a078a23cc009002a07bc01381ad04fe09dc13c827d04e20a0c0c481f104c20ebc0be81e104ae059c122447780220a7c1898017035e0e5c1ce842f086e02b405880aa88eb002400a81ef004e057c123816703c2095c1d7817d03e20984141818904fa064c13844738006003c230815b02a2051c09e813308c6047c10c8217021a0474082812501fa04bc07a813901da050c107814d02ae091c0f082f305ea07240e5820503f911be000800b00120054001800f000e004c00882e705d20bac14f834b0626005c0e081c303de030c0f980c5004e06bc0d6827f032a0ed41db83ef07820cd419b833908ce07ac0e381d102fe09cc0fb80cd01a611b407080e901e203e40808109042a046c23781d308e2073410680eb01e603ec081810b042e0474092812f0272050c0a6815702be059c239835b03ca096412b8169049e05f40b0826102b20624135814f04e205140c98279027609f40f6822f05060e5c0eb81f1073a0b7416d842f03d2078c040837d0736025c047844688e7002c003801300220a7c1ae8313002e00340f78027035e06b413f846102b605440a3813d03aa10641148049015204c41188065016204ec0eb8055015e0514224814f06be05642178161072e05a40f6817304f205f4138818904c111c6000800b000e004c008829f0626005c0f78027035e06b413f834d06b20cb40f281d504b2089c0b4812f02c204e40ac8143029e05340a281570276057c1178167049e075c12b817d04c206241358271032609e413e81ed05060e5c0f8842905ba0b6c04081e903c6025c1be839b011e111a237c0010016001c00982eb08c2056c0a88147027a04cc231821f043a085c085810301f603cc075820d039a0d6419681e503aa096411481690262058409d8159029e0512236c003001e036c10181fd03960bb40e4446b8002002c001800f05ce0ba40e081c3018607cc06280c70196034406c820101a6072c06682fb03ee071a230c009002a11a40c0817702da058c125816b02ea11840bf83af08ce0782234c00700260d241a581ef004e06b413f8195032206340c282650316079c139839103d5119e0048015000e004c1a4834b03de009c0d6827f032a0f041dd81eb03ce09cc0c5826288cb002400a800700260d241a581ef004e06b413f8195077e0ee40f581e704e6062c1314463800e004c1a4834b03de009c0d6827f032a08ac23181d502fe0d941c681e703d6098c139818a88c7001c0098127045604c40ea813b06b605140f2814f04b205640b4816088c3001c0098349069607bc01381ad04fe06540c8818d02ea05fc0c1818908be079c131826503160604139825b03d60e3c0f2445f801200540038013069607bc01383f1072207c40f5828304e209f40c9445d800e004c1a4834b03de009c0d6827f032a0644136826b04c609cc0f3839103d5) (ReplayFast.packedGroup 6 0xebc0f681e1072e09240ac814f028a04ec098822f0452075c10e839d03a610bc16e84770102120c04b809088fb000c0078161048e05640f0814f05ee05140e8813b08fa04c4114811c88ff00040058009002a000c007800700260b9c17482eb069607040e181ef018607cc0628027035a09fc0ca847f076a0edc1f783c107760cd419b846703d611bc0e3817f04e60eb417782f103ee07c40e481cb019a0a0c0fe827d040a064c071827101d60624079826101f605f40818173021605a40898161023605640a78145027604c4230811d043a04540e9810d08e204140e680fd041e03d40764461800e004c0928229025e075409c835b028607940a6825702ae059c0af447f8002002c001800f000e004c17382e905d60d2c0e081c303de030c0f980c5004e06b413f819508d611fc0f28367071e0d6c1ac81eb03aa0734139820b031603a413180f102fe03e40ba810102d60424230816102b2053c0a2813b026208a408e8115021a041407e80f501da083c24382fb0646071c23981f705ee0bbc06681e10392091c0fe815701b60534106814301d604e4079812f01f6089c081811b0226042a243c0010016000c00782e705d207040e180c303e6031424381e1048e055c0a68143027204bc113811b0226121408583210206071c07d81f701e6033407580d3041a11b2243c0010016000c00782e705d207040e180c303e6031417b848708e6033419081f7038d1186000800b00120054001800f000a00441738313002e0084012800d0382070c0f780c303e6031406380cb004e06bc0d6827f08c2056c0a88147027a04cc231811f02d209440b9817d04c206241358271032609e413e81ed033e0e5c1cf83a5035610bc02a807901020264032807d012e029c024805100da022404680a30832115422882f9062e0bec19081bf074e06ec2198459064a0fa42428465027605140a78159048209240ef81e1058e0bcc17a82f7058607240e581d1081e07ec1018219054608340e780eb042203cc08180fa88cb04c41148464890b00040058003001e0b9c0e081c3018607cc06280c70196044c10a810b03a2040c17782f101f607240e580f303f6080c075820c88cb004414f8313002e006400d81af0362046c10e822703a608bc0eb8477073610740d9842488ff00040058009002a001c009801105d60a7c1a58313002e07bc01381af035a09fc0ca8469030211ac12d816b08fe05a412c817f08ca098c0c5818f04e6064c13c81eb04fa07b41e183c507e60e341c58283072e07540e681f104160ebc1d680e903c20744078824901f20564080814f0212051410a813b0236089c11781d7073a10bc22a8099014e028a23fc0010016002400a80070026004417382e905d60a7414f834b0626005c00681c1038607bc06181f3018a009c0d781ad04fe065423580df01ce03bc07b80ff020e043c08b816102b2053c0a2813b026211fc0e6834d06b20d8c1c5832d05fe07ac0ea81c704e6088c11481f7031604ac08e80cd04c604d4069817f027e09640a48153090a11ec23680e101d203c407c81010212044408c8225025a04dc0a0814b02aa05740b2825502f6097c0c3826f08ea055c0a68143027204bc116822703ae046c10d8113042a074c08581d102060fb407d847901e607b40758397073a038c214807901020264056807d012e029c058806f0122028c055848703c209140b3824f04ae05f4130818904d609c423b819304fa0a0c0f882dd05b607a424181e3070a0e6c21d8451074610d2243c003001e0bcc17a81c9039608140fe447580120054001800f048e11d40f083ed05e60bd40e881c90396085c0fe810b040a040c07180fb01e603aa23dc0010012000c007800500220a1414e829f0626005c0f78027035e06b413f846b01be039c07780f701fe041c19181d104260464112812d026e05040a5815502ba059412a817b04be061c137847b090e078416282f3058207240fe80db01c203a407880f90202042410a811b043a089c0e9812f045e04e411981d7028605340ab815f02ce093c12b817d04c20624135827108ee064c13c827d03da067c1cb839d034e10a4040809701120244240832f06d2076424182b90805121e0028011053e0c4c00b81ef004e06bc0d6827f048e09140ab8167049e053412b814302fa04e4130812f045a0624135822703ae09c410d827903a607b423b8397073a10a404080970112023c048848106d2120c16681e307360cfc1f28440890b000c007800500220a7c189801703de009c0d781ad04fe0bdc18f82ef05e207840e48243048e07f40b2815701b609540a680e102f6050c074825f027203c40c3812f01f209bc11381010236042408981110216046410d8103044a074c07d812d045a03cc09b81d701d60504071814b040a05540e5824508f6059c127825702fa09840c4826b04e209e40f68397073a10a404080970112023c048847709020da424182cd03c60e6c19f83e50881120e0088313089a07a2240c00f00220c4c00b81af08360bf420e447786820ddc0f182cd03d111fe000800b0006003c17382e90382070c06181f3018a11ac10580e901e203e4080810908fe0bec19181c703ee033423982f705de07840e4824703fa055c06d814d041a050c075813901e603ec081810b0226046c091812d08ee04dc0aa814b0281)) (q (ReplayFast.packedGroup 2 0xd941b1836703d607540e681e50416096c074816b01e203e4080810908fa044c10a84850216074417d810305de071c07d81c903ee03cc06680eb03fa083406d447d80120054008829f0626005c0f78027035e06b413f811b044e04bc09c8143029a055c23e816904a209640bf818308ba0624138845f04f2) (q (ReplayFast.packedGroup 1 0x2e405b44698002002c00480150006003c003801300220b9c17482eb06920d2c0e081c3018607cc0628469030211ac18c847f03ce0ef41dd83b90722) (ReplayFast.packedGroup 0 0x469017a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x11000000000000001000002001002044211000090000000040000010002010260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000000000001000002001002044211000090000000040000010002010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x511)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x2020220 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x2400a800700260d2c1d883a9004e117c0f58245048e059c0ab8257029a05f40a18261027209ac0978273044e065408d819b042a0a0c0e883ed03e111be0048015000e004c1a583b107560ea4013845f03d6086c113812f0272050c0a6815708de0784124824702b205a40a78259028a05fc09d82630262062c1148273043a065410a819b03a20a0c1f681f088df002400a8003001e001c009834b07620ea4013845f03d60fbc19c81f103a20a0c10a819b043a065411482730262062c09d8263028a05fc0a7825902b205a40b044678002002c00480150006003c0038013000a004417382e905d60a2414f834b06ba0ec41d583a9001a07040e180c303e6009c23280bd0632117c0f581cd041603a407880f9020204240888119044a04b409b8141029605540ae816502de05e412e8467038e1064024806700fe02a4032807d012e02c402a805700b6017403b808b015e112423681f10506066c0ca82730316098c0bf817502d6058c0ad8151028e04f4099822b08de11a4189837506d60c540e280b503ea06dc0fc80c1019e035406d820d01d603cc07d81030216044c08d8227025e04e40a1814d02ae057c0b3817102f6097c23881d706ae112c1d281ed04f209c40c4826904c207a40be82d102e6074c0b4821f048e085c0f0833903a111c600480150006003c1d583a9046208bc114813b023a051410b814f03a2056419c824903c111be0038013053e0d2c22f81eb073e0d7c1c181ed03ae09e4116823104e204e41148189028609840a6817d02ae05cc0af816902ce11bc0b881d302f60b4412f826903d111a600480150006003c003801300220a7c1a5835d07560ea400b801d035e119405d80bd0632117c0f5842f08560e5c194839306360c740da81ed084e09e4138818904c205f40b9816902c205640a78145027604c4114846f03a60b44167846903ae08b41178139044e050c08d814d042a055c0e8824706720782234c009002a003c0038013000a00441a583ab05ae006c23280bb05920a3422f81eb08d20e1c1b781e90182099c13481b704de097c059827702f60a540cc81710502059c12681a3034a09140f183fb03c20c1c1da83b707fa06cc2218345088911be00480150006003c1d583a9043608741138215025e074409c8339028607840a6824702ad11b60048015001e0fbc1f6842288d3004423280bd0632112c21883570616030405981b688cf00040058009002a000c0078007002600140088287053a0a7c1a583b107560ea416c82d5002e008401381af035a06740cb8461030205dc0b68465017a0c6422f81eb04ea0be418b8321066a07440f082150496046c0ad822702a204bc0a38139027a050c0a68157048e05a40b9817d04c2119c0ba825b02fe0794131818b04da09cc0ca827b033607b40cf8283072e0e7c1d281a903e211a421780790102026403e8097014e01b404880a30866114422a836d03760fd423582d103a608741148131046204ec0eb8145073208ec20581dc88d7113c0f44469800a004414f8465017a0c641ba832706d60c540f48433016a0b4404f81b703a6029c060821d013a08a4225823106ae075a233c0010016000c007801105ce0a2414f81c10386030c0f9816b04a209240ac814f028a04ec098822f0452075c08e821d042e074c08582d1059e040c0f180fb01e603ac10680db08ce0d7c2348313038a07d406480cd01a607f410181c905da072a234c007002600441a5835d002e007401381af035a067423280bb017a0c6422f81eb08d207b413d827304d607a41bf8387089a017c03d809100ca01f404b804d00d601cc040842f08560ca41c9831d036a10c4225842706160d5c05980c1036d11a60088017035e119405e831907360e5c1d2842f08a2026405380a288cf001c009801106960d7400b8027035e06b40ce819708ca02f418c845f03d609d40f2844904b2013c0bf806504c601540c5826d04e607a413d8375070207b41cb842e88bf00040058009002a000c007800700260044175829f06920ec41d583a9002e009c0d784610302119405e831907860f141f983c1077e0e341c5838f072207c40f081d103aa07340f281e70506096c0cd816b032a09240c88159029e051409d81310452047410b810b020603ec07980eb041a036c06a80cf08be0bec231820b01d203c407c81010212085408d821d044e074c097822f05a20b3c09c81d7028605340ab824702d2094412c81e302fe098c0c5826d031e07a413c8375070207b41cd839708ae10bc05180a70131119605c80b688c700040058003001e0b9c0e081c3018607cc06280c70196034406c820103f6072c17681c888bf0004005801105ce0ba4144829f002e00340e081c3018607cc06281af038e10640fb81f9009201fc06681f500ca025c06981c500a6022c06c831308be082c07480f101f2040408482150236087411381d3025e08bc167813903ae050c0a68157048e09440f1833f06821072230c009002a001c009834906960ec40138185031611840f583f3072207c40f3828304ca066c0c68195032111860048015000e004c1a483b1004e06b40ce819704ea09cc0c6819504ca066c0f3828307e207c222fc009002a003c1e083bf08451176003801306920d2c01381ad033a065c1ad8365071a07940f381eb04b609d40c0818d04c9) (q (ReplayFast.packedGroup 6 0x11d60008009000a0a1c16a846501760b2408d821b042a074c084810101f203c407480e101b607f40e4829107f111ce0008009000a0a1c16a846501760b24105820d01d2036c07881fd01f2072408083f902120a4410a821d03a511c6000800b00220b9c17582890382070c06181f3062611c40e281d503ea0cb40fc81cd019e083406d80d488df0004005800700260bac1ad835903aa0734113820b023603a410a80f10212040407c445d8016001c009801106960d7400b801d001a009c0d781ad033a11840c08465017a0c6422f81eb02ea117412d817f03ca098c1ac818b083209cc024806704f6019403e81ed00aa018403b8397073e0e94216842f08aa06d418a83e9084d11b600380130696009c0d6819d08be07ac236835f073a07940f6825904f605fc139818b04c511b6000800b0012001c009800500220b9c175828705120a7c1a582d5002e006c0e081c3018607cc01381af035a0674230818108ca02ec164845f03d611b423582d305a2074c1108219021a041407e80f501da11bc0f2825b04b211cc0b5825102fe0c4c18a84710492078c13181c5016a07540ac83e5031607d40db835306aa0cb411c827303f203040e6827b019e0d0c10781ed086e037423a808503fe025c0e4808f07f206cc220446f8002002c00480070026001400882e705d60a1c14482d5002e006c00681c10386030c0f981af08c206040bb846501760b241ad835903aa073420c822b0416012410f80e900ca085c0788053021603e4081810101f60424079821501d60874106822901b604c406a81fd0276033c0e4814503f20fe40a781f5036605640e282490626094c20e834103c511b6005800700260d2c0068027035a06740cb8465017a117c0f5827504da09ac131827302fe09ec0ba825903da05ac0f28397074a09241ad835902b2106411c804908ea0194030845088d7002c003801300220d7400b801d001a06bc23280bd063207a41ba847303ca0d6c1ac838708320124033806500fa015402f8077085610bc23581b5063a0f9c213447380020024003801300220a1c14e834b05b20b5400b8027035e06b40ce84610302119405e831908be07ac12d825902d605fc124826302b208fc0c5823904e609ec0f68397085e026405380a308ea114422983a307d607740ef82a9081511d60008009050e0a7416c82d5004206ec1cc840b03b9119e000800b00120054003801305ce0ba4175829f06960ec41d583a9002e07040e180c303e6031401381af035a06740cb845f03d609d4231846706a60d541ad832b065a11740f281c7039a05ac0fb80cd01a611d410680eb01e603ec081810b0226046c091812d026e05040a5815508e6066c14181f107de0fb423681e103a2012c124821700ca056408e8059029e04940a2812f027604e4098822f0286049c0eb814d043e055c0e9824705a20b3c0b4825103c609640bf826304da07a41c0837f086d11ce0048015000e004c008829f06960eac00b81af08ca02f418c845f03d60654139818b04c605fc12c816902c205640a78145027604c4093847303c209141238167049e055c12b814d02fa050c1308139031209ac097822d04e204940eb8279043a07b40e98397073a0b4416781e903c60dd41bf842f086e02b405880aa88e7002400a8003001e0a7c1d48017035e0ed41db833903a2085c08e821f024a074c097822f05a20b3c09c81d708e6050c047814d012e055c042815f02ce093c12b81e302fa098413581e907020dfc21b44678002002c0048015000e004c00882e705d20a7c1a583b107560ea400b81c10386030c0f980c5004e06bc0d6819d08c2060423280bd0632117c0f581d508ce0d341a7835905fe07940e3825b03ee05ac06680d308e211d407080e901e203e40808109022211bc08c81d3044a0b44167812d026e05040a5815502ba059412a817b04be11dc0cd828303e20fbc1f6846d03c20744025824504920854032816702b2046c02a8257029e089c214842b02fa05141cb8261027607b4117827b03ae09cc1c0826b03d111de0008009002a003c003801300220a7414f834b07560ea400b800d035e119405e831908be07ac0ca82730316098c0bf825902d205840ac814f028a04ec23b81e1048a091c2348167049e055c0f4825703c605340be814304c204e40c4812f045a09c411381d704f2046c1c0837f03da085421583970736074403c8099015a0ecc03e80a7016201ac03780a3015610c4228843b070a0e8c21a447780120054001800f000e004c008829f06960ea400b81af08ca02f418c845f03d60ed41db833903a2085408d8227045e11cc0eb808f012e0204214842b072e0e040f681e904f209c413444758006003c06d820303fa072c17681c888e7001c009829f0696117c0f5812f045e04e40eb8143029a055c0af8167049e095c0f1817d04c20624135827103d209e41bf81ed0736111a238c0010016002400a8003001e001c009801105ce0a241a583b107560ea40e081c3018607cc01381ad033a065c22f81eb04ea0c4c1ba81c503ea07e406780d501b6038407480f101f2040408481110232089409681370282052c0aa846f03a60b440f4826d04c605fc12c816908d207841f7833903e2074414182150336046c0ca822704e604bc135813904c2050c0be814d04ae055c0b3815e88d3) (ReplayFast.packedGroup 4 0xd7c0ea81cd083204bc114820b00fe04e408e80e9012e050c10b80f10126053408580f908b2055c0818101048e03ec084816901e608540b980eb043a05f423981d304c200ec168826b007a00e42354471800e004c1a5845f03d6095412c817b02d2097c1238157029a050c09c812f024a047410b810b020603ec07980eb08e211d41ce838103da09e4138818904d209840f4817d05a2095c0e98167043609140918155025a052c0a0813688eb0004005801300220b9c1758289002e07040e180c303e606bc23280bd063211d40ea8225044e04b408d821b026e08540e9814102120b44167814b0202055407c824501e2059c12780e904ae078c070820b02fa036c0e6826101aa0d3413580cf085607a40fc808106fe07d404b81c501120cfc20e44758002002c00982e705d60a2414f80170382070c06181f3035e0d4c1aa832d039a082c10680e901b603c406a80f9019e04040fc810903ea08540e2811b043a048c0e9812d059e04dc0a0814b02aa091412781e3067e0d0421b841d010a025c044445d8012005414f83b1004e067c14181a1035207c422e816b049205640a78145027611d423b812f045e04e40eb8143029a055c123816902e611b4130817c88ef000400582eb024a089c08e81d5042e0cb408581cd020611cc07d80f301d5))) (q (q (ReplayFast.packedGroup 3 0x30c0f980c501b2118c06982fb019a07dc0e344678002002c00480150006003c003801305ce0ba4175829f06920d2c1d583a90382070c06181f3018a11840c0817702da117c0f581e708ce0bec1918337038e07440f081f7049603340ad80d302a203640a380df027a039c09980ef025203dc07f810704260464090812b026a04fc0a481530486059422e819b032a09cc0c5826302fe05d40b5824902b2053c0a2813b026211c40eb822f08de079412c8169048e055c0a68143027208b409182250236075410a832d02120734080820b01f203c407444718002002c00a800700260bac006845f08e207941ad835908de) (ReplayFast.packedGroup 2 0x51409d81310452118c07480f101f2040408482150236087411381d3025e08bc16882cf0272075c0a1814d02ae091c0b4825104b2078c0bf8183031209ac13881e904f20dd41bf838103da11341cb8091085e025c04044638002002c003801305d6119c1b181cd041600040058003001e0b9c17481c10386)) (q (ReplayFast.packedGroup 1 0xea400b8027035e11840c08465017a0c6422f81eb08ce0ef41f883bb07720d941b381f103c207440ea81e50506096c0cd816b032a09241398159029e) (ReplayFast.packedGroup 0 0x120054003801300220a7c1a583b10756))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x11000000000000001000002001000144221000090000000040000010002001260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000000000001000002001000144221000090000000040000010002001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x50a)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x2220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x55c0af816704ae05f4130818904e2064c0cc846902b2053c11c8145027608bc0eb846703e20fbc0f0824702d209640bf8263031609cc0ca827b033607b40cf8397073a06a421780ad016202ac21c81bb0732102c0ee4467800200240028011050e0a7414f82d905aa0c3c18280170042009c0d78465017a0a0c140819b035209e40f68397073a10bc05680b1015610e40dd839908160772234c009002a0ec41d5802702c209240b481e104b20fbc0bf81f104c60a0c0c5819b032a09ca235c009002a000c00783b10756009c1f6833903e207841418247033605a40ca825904e605fc0c5826288c300040058009002a000c007800500220b9c14483b107560ea40e081c3018607cc23280bb0592047408a810d020a03f407a80ed041e0374230846b01b6083407580f301f6040c0858113042e046c10e81d10246074c1f68339064604b414b81f103c2072c09b82ed052605040e4814b03fe0554067824503f2059c0fa8257038a05f41978261018206240db82710166064c14a829b03320ff40d2828088d7002400a8003001e0ea406a81fd019e072423582ed03a20c8c0e544618002002c004800500220b9c143828905ae0b540e081c3018607cc23280bb05920a341018205041a03540fe80eb019e072407981f901f607d408181c502160cbc08980c1043a06dc0e980b3016a0a5c14a829107f200c40218037008e00d401f83fd060e0fea231c0010016002400a8003001e001c009800500220b9c1748287053e0d241a5835d07620eac1d482d5061e0c1400b800d0382070c06181f3018a06bc23280bb017a0b240ea846302d6058c0ad8151028e04f423081eb08d208a408e8467022a074408683ed07720c8419c8323020a07c40f381c70832078407e81f7009202a412480f5019a0194058815901da034c02a80af029e083c06c8449028a0374105813b01d203c407c81010212044408c8225025a04dc0a0814b02aa09140b3817102f6097c0c3826f08da072c1018205041a07f407581c901e603ec081810b0226046c10e822703a608bc14881d707f20d7c0d0842f05020e5c0cc827703d911b6000800b0006003c002801105ce0a2414f830f060a005c0e081c3018607cc0d78465017602f416482ed039207fc0fe80cf01b607e410681f501d60714079832f01f6030408181b7021602cc089811b043a089c0e9822f052e0a54149829b03ae0ff41af81a5085e0a041cb819904ee07b2234c00b00120054001800f000e004c0028011053e0d241ae83b107560c3c1828017001a009c0d78465017a04c4118813b03ae05140a7815902c209240b481e102e60fbc1dd833502fa07c40f3841904c20a0c02480a90312066c03280b104e201540578279089207b41af8397085d119e000800b00120054001800f05d20eac08e82170216040c07d80f301d6083406d846701aa033c23581c705f60cd40e581e108d209240a28159029d11ae000800b0012001400882e7050e0a2416b82d50382070c06181f3018a119405d82c9051a07dc0fc80cd03ea034c0fe81c501b20724197820b018203a40db80f1016602d407c81010212085410e81d3052e0a5414883f90062010c01b8047006a00fc1fe830707f51186000800b00120054001800f000a004417382e9050e0a241d583a905ae0b540e081c3018607cc062846501760b2414683c1077e11840f081d1023a092410b81590216053c081814501f603cc075820d01b60354067846708d2072c17d81c703ee07e406681f501a607f40e280d903920cbc10580c101d206dc07880b3016a03e40808109042a08740e98297052a0a441fc8031008600dc0238035007e0ff418383fa88d3000400580090006003c002801105ce0a74144829f05ae0b5400f81c10386030c0f980c5018e032c23280bb05920bb40e481fb03fa0364066820b019203a40fa80f1038a03e41978101018204240db82150166046c10e822703a604bc16882cf052e0a4c14d829504660ff40ec8035008a00dc02380330082101420181b90542101a233c00100160024002801105ce0a1c14482d705aa07040e180c303e6031406380cb01a2119405d82c9051a0804101820b01a607ec07480cd039203c406480f903ea04040e28109065e0854060821d036e074c05980b5052e0a4414a83f90062010c01b8047006a00fc1fe830707f5118e0048015000e004c1a4834b0762009c0ba817f08c607ac1f9838f072207c40f281e70506096c0cd8181032a09940c8818c88c7002c0078007002600140088349061e0c141928017001a009c0d781ad033a119405e845f0302096c23181e506c20e541b381e704c6062c139827b03da0e5c217805500f2019403e804900da106417c83170865119605c80b688c7001c009800500220d24187830506d2005c01381af035a06740ba825b02fe07941b381e704c6062c139827b03da0e5c1cf83a5085e112c03c807d00e5117e0c2845f031511860048015000e004c1a483b10756009c1f983c1071a0e3c1c881f103c207540f281e7050608a40cd8131032a04ec0c88145031a053c13281590302092412d816a88bf002400a800700260d241d88027035a06740cb827504e606340ca82650336079c14183f103e11176003801306920d2c01381ad033a065c1ad8365071a07940f381eb04b609d40c0818d04c9) (ReplayFast.packedGroup 5 0x8bc16882cf0272075c0a1814d02ae057c0b3824f04ae078c0be826104d607a41c0837f08561134040809701211196000800b00120054001800f000e004c0028011053e0d241a583b107520c3c1828369002e009c0d78463069a0d641b1838b065a07940f381eb03aa11940e883ed064611ac0f88157050605340cd8143032a04e4139812f0316089c131817f04b2117407080e901e203e408081090222046410d822503a604b411682d1059e04dc0eb8141029605541228167049e095c0f1817d04c209ac0f4838106fe10ac2268081012e024222ec0010016000c00782e705d207040e180c303e6031423182ff038e07dc06680d301b6080c0fe81cb05da0722232c00100160024001800f000e004c002801105ce0ba4143829d05120d241a582d705aa0c3c18280170036007c0e081c3018607cc0628027035e06b40ce8465017602f41648463069a0d641b1838b065a0bfc0f281e703d607540e3845f03ee0604066825b01a605ac06c846901be0564073814f01de051407b813b01fe04c40838229023a084c10b810b020603ec07980eb01c6037422e81c905da118410a8109020203e407880e901c2036c10180d50396033c0fc81f5038a0cbc06081b7016602d4184846703a6086c113812f027208cc0a181d9029a055c123816904b205fc131818b04e6065413d819b03da067c1cb81a1034e10a41fc8405010206cc0dc80970112107a233c0010012001414382d705aa119405d82c9051a0a5c148829507f200c40218037008e00d401f83fd060e0fea230c001001600240038013000a0a1c1a4834b05aa119405d82c908c60d641b1838b065a07940f381eb03aa117c0c0825b02d611a40ac814f028a04ec09882290236087411381d3025e0a4409c83f9028606840a6819f02ae066c123819502d209cc12c818b04c605fa22ec0010016001c009800500220b9c1748289053e0d241a5830f060a0da400b81c10386030c0f980c5004e06bc0d6819d032e118c1a6835906c60e2c19682ff03ca079c0f581d5038e09d422f81f70302033412d816b08d205640a78145027604c411481fd03fe036c06780e103f203a40fa80f1038a03e40808109042a046c10e822703a604bc11782d1059e04e40eb8143029a055c123816904a209640f1817f0682098c13681e9070211342158091012e0202231c0010016002400a80070026001400882e705d20bac143829d053e0d241a583b107560b6416a830f060a005c01081c10386030c0f980c5004e06bc0d6819d08ca02f40e6846306a60d541ad8365071a0cac22e81e503ce07ac0e3816b03ee03340698461024a04bc09c8143029a)) (q (ReplayFast.packedGroup 2 0x4c0028011053e0d241a583b107560ea4187830506d2005c01381af08c60d341ac836307160cb40f281e703d6075422f818104b605ac2348159029e051409d8131045211940f083ef066e0ce40f8845d03a20a0c070819b01d20654078827301f2062c0808263021205fc10a82590236087411381d3025e) (ReplayFast.packedGroup 0 0x800b00120054001800f000e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x10000000000000001000002001000244221000090000000040000010002001260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000000001000002001000244221000090000000040000010002001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x50a)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x2220 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x94406d825901aa05fc067826303f2062c13681f504e6071413d81ed072e0e742178099015a029c05880a30156114421b839b06ee078c16f81e888ef11ac05d829705220ff223cc0010016002400a8003001e001c00982e705d60d241a583f707c20f740e081c303ce07ac06181f3018a031c06580d1004e11ac05d81d50452089409681370282052c0aa824502ce095c0be8261031209c423c81cd08ee0bec0e58201041603a407880f90202042410a811b043a089c0e9812f052e0a4409c8143029a055c123816904b205fc131818b04e606540cd819f050606940f882e107f911de000800b00120054003801300220b9c1748285050e0a7c1ae83e107ba005c011800d0382070c06181f3018a06bc23580bd078e0c640e3841903ee012405480cd00ca02c4069805500c602bc06c844904160f3c074845b01e206f407c81010212085408d821d044e074c117829103ae0fe41af81a1085e067c1cb819b04f207b223cc0010016002400a800700260a7c1a4834b07ee0f841ee81e703d6009c0d6819d08d602ec1a6835105fe11e409c8143029a055c123816904b205fc131818b04e6065413d819b03da067c1418477034a07c40eb82e1045e089c10d81d3052e0a441fe44798012005414f83f7004e11ac05d812f045a089c0eb821b03a60a5c148847703da09e40cd819f050606940f882e107f911de0008011050e005c00c800d035e06c423580bd078e0c641ce8397085601e404c807d014e01a403680a3086611441cc842088eb000400582e705d20bac0e081c3018607cc06280c70196034406b80df041203640e680d305fe03340fb81c688e7000400582e705d20bac0e081c3018607cc06280c7019607ec0fe80d9019a082c0fb81cd05fe071a238c0010016002400a8003001e001c009801105ce0a7c1a4834b07c20f7400b81c10386079c0f580c303e6031406380cb035e11ac05d80bd06320af415f82ef05e207240fd845f01c203a407880f9020204240888119043608940e9812d045a0a5c09b81d70282052c0aa824502ce093c12b817d04c20624138819304f206640f68281073a0e5c1ea81a5085e0ff404c82ad014e078c051839b08a111be000800b00120054001800f000e004c00882e705d20bac14f834906960f841ee83d9002e07040e181e703d6030c0f980c5035e11ac05d80bd06320cac19681c7039a07dc06680d301b2082c07480f101f20404084846d03a20af415f82ef0392117407580f301f6040c08581130236087409181d3025a08b414b813703ae05040a58155048a059c127825702fa09840c48271032609e40cc81ed05020e741cb83d5034a10bc1fe8099055a029c0f180a307361142236c00100120054001800f000e004c0028011050a0a1c14f834906960f841ee80170046079c0f581af08d602ec05e83c70632085c10a810b02360874081812303a603ec096822d053203cc09b81d701d6050422e814b039205541778291048a10440b3824f0052095c017817d005609841fc818904d606f4138827903da0e741cb83d5085e01e404c807d014e01d4051845b08a20f441cd81e9059a078a234c0010016002400a8003001e0b9c1ec81c10386030c0f980c5018e032c16282c705e60bd417b82c3039207440fd845f01c203a407880f90202042410a811b08d20494113811d03aa085c22e810b01d6040c07d80f288d300040048015000e004c0088287053a0a7c1a4834b07c20f7400b81e703d606bc23580bd063204bc117813903ae050c0a6823902ae08fc0af816704ae05f4130818904e2064c13c819903da0a041ce839707aa06a40d5842f08d2026415280a7014611441cc840903b911ae05c80b688d3004400b8021004a06bc18c839707aa10bc04c80a70146115422881bf074e06ec20781de88cf002400a800700260d241a583f707c20f741ed81e703d6009c0b0824902d2078412c83af02fe07c413182830316066c0ca827288c7002400a800700260d241a583f707c20f741ed81e703d6009c09384630262078409d83af028a07c40a7828302b2066c0b0819502d209cc12c818b04c605fa232c009002a001c009834906960fdc1f083dd07b6079c0f58027043a11940f083af03e20a0c0cd819504e6062c131817f02ea05ac0b1815b02a2051c09e813308ce07541ad845d03ca03ac12c80f302d203ec0b0810302b2042c0a78217028a087c09d8131024d119e000800b000e004c175822b0452087c09882170276042c0a28103029e03ec0ac80f302c203ac0b4820d04b207341ac81e488cb00040058009002a001c00982eb06920d2c1f083dd03ce07ac01381ad033a065c13a818d04ca06040bb816d0496056c0a88147027a04cc231821f042e042c08180fb01e603ac22e820d03aa073411483590262079409d825b028a05ac0a7824902b1118e0048015000e004c1a4834b07c20f740f381eb004e06b40ce819704ea06341328181024e08ac09881d502760d6c0a281e5029e096c0ac816b049111860048015000e004c1a4834b07c20f740f381eb004e06b40ce83d507a607b40f2827b04b209cc0bf818b04c5117e000800b0006003c17382e90382070c06181f3018a036c10181fd0396033417d81f7038d1176000800b05ce0ba417581c10386030c0f980c506560cb40e381cd03ee083406680db03f9) (ReplayFast.packedGroup 6 0x74408182ef05e203ec0e480f303f603ac106845e88d700040058009002a001c009800505ce0bac1a4834b07c20f741ed83d90382070c0f381eb018607cc06280c70196009c0d6819d08d602ec23a81e506b60d640ea81cd08e603a407880f90202042423381ed04f609cc0c5826302fe05d40b583af075a0b840f081d1049208540ac811b029e089c0a2812f027604e409881430452053408e821d02ae085c0e9824702160a5c14c8169020605cc07d817d01e609840758189041a09c413c819b033e06941fe84770526072422f81fa88cf002c00780070026004400b800d035e11ac05e83c7063211d40f283d306b60d641cb839f085e015403c806500fa0124036841905f20c5c21944738002002c001800f000e004c17382e905d607040e180c303e6031406380cb01a211d40f28359039a11cc10581c901b2080417680d30396033417d81f7038d11d600480150006003c0038013000a0d241a583e107ba0f6c1ec81e703d6009c0d6819d032e09d40c68265030211ac05d80bd08ea039c07780f701fe041c12d816b02c6119c0ad815902a2053c0a38145027a04ec099813108d2118c23c81e107aa11840f6816904f6091c1398157029a050c09c812f024a04742388109020203e407880e908e60724177828f03a2084c08c846f05c211740ea8225044e04b410d813703a6050423b814b034a05540cf82450336059c13c825704e205f40c4826088bb000400582e705d20bac0e081c3018607cc062832b065a071c0e681f70416033406c80d288df002400a800700260d241a583f707c20f740f381eb004e07c4141819b04f211bc13881d503120894130812d02fa04dc12b814102ce052c122815488e3002400a8007002600141a4834b07ee0f841ee83d903ce07ac23580bb022211c408c81d3053211740cd827904e20624130817d04ae059c12281550296050409b812d0246089408d81d5042a07441d6846f03e11176004801507ee0f64013819f050606940f883ad05c2074423b8215042e072408d810b044e040c0ea80fb08ba03cc0754469801200541fb8027075e07c4141819b08d111c6000800b00120054001800f05ce0f6c0e081c3018607cc06280c70196086c091812d026e05040a5815508e2078417981c908da07ea23cc0010016002400a800700260b9c174834906960fdc1f083dd07b207040e181e703d6030c0f980c5018e032c0138479039207ec23980e901e203e40808109022211ec0e9846d02d209640bf8263031609cc0ca819b050607c41d681d1042a119410e80db045207f40ea80cd065607dc0e3447b800a11ac05d8297053211ea236c009002a0f6c10d846d03c2091c0ab814d028604e40978125044e08740ea811308ba042c075810301f603ca236c009002a000c00783d905ea0bdc22f81d108ca0852238c009002a001c009834906960fdc1f083dd07b2079c0f58027048e09140ab8167029a095c0a1817d027209840978189024a09c410e8279042a066c0e88283075a07c2239c0e101b611ca23dc009002a001c009834906960fdc1f083dd07b60f640f381eb004e11ec0f8828303360654234827303c2062c131817f04b205a41238157029a050c09c812f024a047423781d5044e11c408d821503a111ee0058009002a001c0098011053e0d241a583e107ba0f6c1ec801703ce07ac01381af035a06741d783ad05ca0b8c17082dd05b607840e882150236048c09681370282052c0aa824502ce095c0be8261031209c423d819b033e06940d583fd05160a9c23681ed04f609cc0c5826b04c607a40bf83d104b205a4127824703c6055c0a68143027204bc116822703ae07541c0837f06a60d5421b844d010a025c048446d80120054003801300220d241a583e107ba005c0f381eb004e06bc0d6819d032e09d423580bd078e0c641cb846d04b205fc131826d03d20f441d0842f00f2020404c807d012e029c03a80910146116c226844f08aa11441c483a7068e078c128824702ae08f40a681df046e103415881da88db004414f8017035e11ac05e831902d2093c12381e302ae05340a18139045a075c1ce839b085e114404c80a7014511ee0048015000e004c008834906960f841ee801703ce07ac0d7846b017a0f1c18c819504f209cc0f6818b04d60e5c13181e902fe0f441d08259085e093c03c80810132078c03e8097014e01d404880a308b611341a3845088f300040058009002a000c00780070026001400882e705d20bac14f834906960f841ee83db07b2005c0e081c303ce07ac06181f3018a06bc23580bb017a0c6423a80e701de03dc07f810705da0bbc179828f03a20784109811908f20d4c1aa832b065a071c0e681f7019a034c06c820b01d203c407c81010212085408d8123025a04dc0a0814b02aa09140b3825702fa09840c4827108f6066c0ca827904e607b40c5826b072e098c0bf825902d2093c1238157029a050c09c812f045a04940eb811d043a11b41ce81d3085e0b7416d808103d2078c04b83d106fe0244226447b8002002c0048015000e004c00882e705120a7c1a4834b07ee0f841ee80170382070c0f381eb018607cc01381af035a06740cb827508d602f418c819f050606940f882e108ee074c10e821f024a085c097822f021604e40eb8103028603ec0a680f302ae03ac123820d02d2)) (q (ReplayFast.packedGroup 2 0x5840ac814f028a04ec0988229023a11cc08d8227025e04e40a1814d02ae091c0f082f305ea0bdc0e481d103f6085c22f810b041a040c07580fb01e511ce000800b00120054001800f000e004c17382eb07b207040e180c303e6031406380cb08ea07941ac81cd08e603a407880f90202042408982150216) (q (ReplayFast.packedGroup 1 0xf741ed83d90382070c0f381eb018607cc06280c70196009c23a81e506b60d640ea81cd08ce07b423581f10506066c13c8271031209840be817302d2) (ReplayFast.packedGroup 0 0x10016002400a8003001e001c00982e705d60d241a583f707c2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x12000000000000001000102001000044211000090000000040001010002000260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12000000000000001000102001000044211000090000000040001010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x441a4834b07c20f740f381eb004e06b40ce819704ea1174059829503a611dc0978139028605340ab824702d211e40bf8263031609b413981e904f60f4423981ec88f305d40b5847888e7002400a800700260d241a583e107ba005c0f381eb004e06bc0d6819d032e09d41cb83d508b601d403e8079085e0e841cf81e903ca09b412c826302fd11760048015000e004c008829f06920d2c1f083dd002e079c0f58027035e06b40ce819704ea02dc23180bb01820f3422e827304f607b41cb83d508b601d403e8079085e0e841cf839d03d207940eb826d045a098c09c817f028609640a68169048e055a22ec009002a001c009829f06920f740f3818b04d6098c0f4817f02ea05ac1248159029e051409d846103ae08bc1168227027207540a1835b029a07940ab825902d2091a230c017035e0e041bd844d00f6024403e809700ea020422d8393085d11ee000800b00120054001800700260014173834906960fdc1f083dd07b6008c0e081c303ce07ac06181f3018a031c065802703e20a0c0cd819504e6062c131817f02ea05ac0b1815b02a2051c23d81bd058a07841248159029e051409d813108c207240fd80d908ba038407480f101f204040848111023211a40be826108f2074c15a847d08e511e610d847908ee055c097814d028604e222ec0010016002400a8003001e001c009800500220b9c17482eb05120a7c1a4834b07ba0f640e081c303ce030c0f980c501b611740fe846b05e20334097822f03a2104406481f70272075c01481f5038e050c01781c505fe0cac0a6802d039a07540ab8465041608a412380b301d205a423180f102e6030407c817d079a0ccc0808261021211b410a82b5043a074a230c0090006003c003801306920d2c1778461082202fc0148463005e02cc016846488d7000400582e705d20bac0e081c3018607cc06280c7019607ec0fe846b01b2033408481f70202071c07c82ff01e20734074820a88c30024001800f000e004c1a4834b05de0abc2088461005200bc016446b8002002c00480150006003c17382e907b207040e180c303e6031406380cb03f611740fe82f1019a07440fb8215038e046c195822703a911ee000800b00120054001800f000e004c002801105ce0ba41758289053e0d241a583dd07b60f640e081c303ce030c0f980c5018e032c23d81c903f6036423580db08ba07f417882f5019a074420881e1019207dc014824903ea071c0178159038a0bfc195802d029e07340ea8465028a082c059813b01d2118c09880f1018208a407c83cd0202042410a811b043a089c0e9812f045e0ad409c81d702860ccc0a6846d02ae0984123817d02e605a2235c001001200540018007002600140088285053a0c0c1a4834b07c20f741ed81e703d6038407480f101f204040848111023211a40be8261031209ac138819304f206640f68281072e0f540d3846b05960acc15a80b303a6118c10d80bf08ee0ffc09782c1027207840a1847902ae0532235c001001200540028011050a0a7414f830307b6005c00f8021035e11f4236847303d206e41d0842f00f2026403e80a700e20284051845108aa06ec1a383a708de0304202843f03b2118c1cc82350166075c14a822f03a611dc10d446f803206c41bd83c9087911a6000800b00120054001800f05d60f6c1ec817302d205840ac814f028a04ec0988469023a11bc235847102ce042c0f0815f02060bdc0ab80fb03a205340798215028603ac08d8139041a04bc0e68227065a075223ec009002a001c009800500220d241ee81e707a20f3c1e681e903ca0304135846304c202cc0be829504ae074c0b3821b08ee057c0978157027205340a1447b80020024001800f000e004c0028011050a0a1c180834906960bbc1798411005200bc015802d07f20aac23044798492091c0ac8169029e09640a281e5027604c423a44778002002c1758125044e08740ea8113065a042c0e68103041a03ec07980ea88eb0004005800700260bac1ad835903aa0734114820d043a03ac08980f30216040c07d447380120054003801306960f8400b81eb035e0624135827103d209e40f6839707aa0e8422d842f00ea01f403c44718002002c175846b08de042c0b38103048a03ec0aa80f3029603ac0a0820d026e0734096832d044a0752236c009002a001c009834b07c2005c0f581af031209ac236827103d2024413c809703da02041cb83a1085d11be000800b000e004c175825708d6079408583590206073407d820d01e603aa236c009002a001c009834b07c207ac0c4826b04e207a413c844d074207b2235c009002a000c007800700260f6c1ec8113042e046c0e8812305ee04b40f08137048e05040ab814b029a05540a182450272059c0978257044e07941ad81d488d3001c0098125045204bc0ea813906b6050c0f2814d04ae055c0b3815e88cf000400582eb043e087410b822902160754081832d01f6073407980eb04191196002829505661052231c1b7016d11860028417056a104a22fc009002a001c009829f06920d2c1f083dd03ce07ac01381ad033a065c13a818d04ca060409882310276075c0a2814f02b209240b5825b03ca0f4c1af83570896116c043809701291176000800b0006003c17382e90382070c06181f3018a036c10181fd0396033417d81f7038d) (ReplayFast.packedGroup 6 0x1c009801106920f741ed83d90046079c23a80e701de03dc07f810708de02f41e3831908f60ebc1d681e103a2084c23683e3037a11dc23c826302fe11a40e9821b08e6117409781690272091c0a18157029911a60048015000e004c002801106920d2c1f083dd07b60f640f381eb004e06b40ce819704ea0634132818102ee05b423a80e701de03dc07f810708de02f41e3831908f60ebc1d681e103a2092c109815b023205440a3813d08d2036c14a82db016611ac05f846288f300040058009002a003c003801300220b9c174828906920d2c1f083dd07b60f6400b81c10386079c0f580c303e6009c0d781ad033a065c13a818d04ca06040bb816d08de02f41e3831908f60ebc1d681e103a2092c0ad8151028e04f423480db01aa033c0c5826d08f209cc0f4837904f607140f681f5072e0e840fc842f038e01e417c831700fa01b421944778002002400a8007002600140088285053a0a7c181834906960f841ee83db07b2005c00f81e703d6009c0d781ad033a065c13a818d04ca06040bb816d08ea039c07780f701fe041c23780bd078e0c6423d83af075a07840e8824b0426056c0a881470182118c059829503a6086c239812f0272050c0a68157048e05a422e817f04c6062c136847904e607a40dc819504f6066c0f6819f072e0e840d3842f080a01e404c81d900fa029c11a8071014608bc22881d7068e0e6421f445d8002002c0048015000e004c00882eb07b60f6423780bd078e0c6423d83af075a07840e8845d02ea09640b581e504920d6c1ac815903aa07340a7820b028a03a409d80f1026203e41148101043a0854084445d8002002c001800f05ce0ba40e081c3018607cc06280c70196034406c820101a607ec06681c903ee0bb40e382fb039511b60048015000e004c0028011053e0d241a583e107ba0f6c1ec801703ce07ac01381af035a067423a80e701de03dc07f810708de02f41e3831908f60ebc1d681e103a2084c23680c108c602cc05a829503a6086c22e81ed04f609cc0c5826302fe05d40b5824902b2053c0a2813b08e604bc117813903ae050c0a68157048e05a40b9825902fa079413083d306be09ac22d81e900ea01f403c807b08560dc422744738002002c004801500220b9c17482eb07b207040e180c303e6031423780bd078e0c6423d83ad03a20494113821d03aa0854195832d0212071c0e6810103ee03e406680f101a603a410580d888bb002400a8011053e0f6c1ec8017035e11d407380ef01ee03fc083846f017a0f1c18c847b075e0eb40f081d10426046422e839707aa11cc22d816900ea091c03e815700f205342178143073a04e411681d688db002400a80070026004414f834906960f841ee83db07b2005c0f381eb004e06bc0d6819d08ea039c07780f701fe041c23780bb017a0f1c18c847b075e0eb40f081d10426046422e846d02fa098423b8169048e055c0a68143027208b40eb846103d209ac139827b03da0e5c1ea839d085e116c03c807d00e911be05c80b688ef002400a8007002600441a4834b06ba0f841ee8017003a079c0f58027035e06b40ce847303da09ec139818b04d6098c0f4817f04b207941e983590706116c0318075012a0294032807d012e029c026807900f6021c04d842f0856113c226844b063a06d4198842706e610c2236c17308da05a409c82470286055c0a6445d8002002c17382e905d607040e180c303e6031409182250236075410a832b065a04240e381cd020207dc07c80cd01e2034c074820b01b111b614f812d045a04dc0eb814102960554122816704ae07941e9835706be116c2258095012e021a235c001001200540038013000a0044142828706020d241a583e107ba008c0f381eb037a0f2c19e81e308f2098c0bf817504a2091c0ab814d028604e4097846b03920a441fc81a1033e066c0ca827308da09840be817308ba093c0968245026e05540a5814088eb000400582e705d20bac0e081c3018607cc06280c70196034406b80df041203640e680d305fe03340fb81c688bb001c0098121044a04ac0ea813506b604fc0f2814904ae054c126824288d3002400a8007002600141a483dd0046079c07080e901e203e408081090222085408c811b08d2048c0be812d04c204dc0a0814b02aa091422e83e307be06f423a847703a60a5416d80b308c602fc06083cb067a078c127847904c605fc0ba825904a20794123835b02ae07540a68227028604e4097447980120054003801306960f8400b81eb004e06bc0d6819d032e09d40c5826d04e607a413d81ed072e0e84217844d0102025c04844778002002400a8007002600140088285053a0a7c181834906960f841ee83db002e007c01081e703d6009c0d781ad033a065c13a847708f205fc131818b04da09cc0f4819504f6066c0f6819f072e0e840d3842f00f2020404c807d012e029c03880910142028c226845108aa06e40dd8347074e11bc202843f03b20e6411a822f03ad11d60048015000e004c002834906960f841ee81e703d6009c0d6819d032e09d40c68265030205dc15982b505be02cc0e9846308ee030409783cb0272078c0a18253029a09240ab8159048e053c128814504b604ec0f2813108e91176002801108ba0acc15a80b303a6118c06083cd08be049c233445d801200540038013000a)) (q (ReplayFast.packedGroup 3 0x55a236c009002a001c009800500220a7c1a4834b07c20f741ed83d9002e079c0f58027035e06b40ce819704ea0634132818108ea039c07780f701fe041c23780bd078e0c6423d83af075a07840e8821308da0acc15a82df0166074c231821b08e602fc060812f0272050c0a68157048e05a422e817f04c6062c139827b03da0e5c1ea847708b601d403e8079085e0e7c1ce81e503ae096c117816b027609240a28159029d11de0048015000e004c008834906960f841ee801703ce07ac01381af035a06740cb8275031a09940c0846f017a0c6419d83cb03c6094412d81e5073e112c217807300fa01e2236c009002a) (ReplayFast.packedGroup 2 0x1200540038013000a00441a4834b07c20f741ed83d903ce07ac01381ad033a065c13a847501ce03bc07b80ff020e11bc05e83c7063211ec1d783ad03c20744109846d07a20f34060846301660a5415981d303d2086c239826d025e098c09c817f028611740a68169048e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x12000000000000001000102001000044211000090000000040002010002000260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12000000000000001000102001000044211000090000000040002010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x46c10e822703a604bc16e82db027207a40a1826d029a098c0ab817f048e05d40b4825102e609640f1817d03ca0f2c13083d306b2116c1358063012a09cc032809704f6012404181ed08320e5c17c8317086511b6000800b00220b9c17482eb05120c4c0e081c3038a030c0f981f50192033406980d901c2082c06d81cd01aa0bfc06781f9038d117e000800b00220b9c17482eb05120c4c0e081c3038a030c0f981f506560cb40e381cd03f2083406780db01a9119e000800b00120054003801300220b9c17482eb05120d241a5831307ee0f841ee81c1038607140f381eb018607cc0fa8027035a06740cb8275031a09940c08125045204bc0ea813906b60cac196814303ca071c0e6814d04b607e40ab816b019e119c06a817f01b6098c106818b01d609cc079819501f6066c0818283021607c422f821688d7002c0048015001e001c009800500220a7c1a4834b06220c9c1b5831507c20f7405a80b7036e00340f381eb004e02f406081ad033a065c13a818d04ca060409882310276075c0a2814f02b209240b5817504b605fc0f2826307a60d6c1ac835706be062c225827300ba027413d8065014e07b4024809f072e106417c8317086511a6000800b00220b9c17482eb05120c4c0e081c3038a030c0f981f5024e08a408f81d504320cac196810d038e073408281f901fa033c07a81ff01da083c06e4467800e004c123824902d2056412c814f03ca05141ad813b03aa04c4114445f80120054003801300220d241a5837507c20f741ed81e703d6009c0d6819d032e09d41d781e1048e117c0b4821f03a60b740f4826d04c605fc0ba825902d60794124835b02b207540a78229028a04ec098445f824e117c09881590276053c0a2445d8012005400183f7057a0eb422e81f088cb002400a800500220c541fb83d9016a02dc05d811d043a085c0e981d105320eb422e81f088c3002400a8003001e001c00983db07b205cc2308169023a085c0e882f703c2091c122815702ce053412b814303ca04e41ad812f044e0752231c0010016004417382e905d60a2418981c10386071406181f303ea038c10680dd039a07fc17f80cf03f2071a230c12508c204bc0b3813902be050c0ab814c88c3001c009817304ae05a40f2816106b605640ea814f0452051409d813088bf002400a800700260d241a583e107ba079c0f58027035a06740cb8275031a09940c0817702da0924125816b02b6096c0a881e5028e0d6c09e81d5026608aa22ec001001200540038013000a0044142834b062a0dd41f080b5016e06dc0f58027017602fc14682810506068c0cd83fb032a0ae4139826b03d1) (ReplayFast.packedGroup 4 0x8a4096811d026e05040a5815508de078417982f7039207440fe821701b6042c231810301d603ec079446f80120054001800700260d241a583f707c20f741ec81e703d6009c23680e901e203e40808109048a059c23781f10506066c0ca82730316098c0bf817502d609240ac814f028a04ec23881e504ae09640be816904c2091c0c4815704e205340c98143033204e40978227023608540e882bb08b911c6000800b00120054001800f000e004c00882e705d60a241a4831506260f741ec80b5016e07040e181c503ce030c0f981f50192033405e846d01d203c407c810102120f4c1ac81cd08e209840be817302d2091c0ab814d028604e409782270236044c10a810b03a2040c17780fb039203cc0fe80eb041a036a238c009002a000c003801300220d2c1ba83e107b207ac23680e901e203e40808109031209ac13881e9032609e40cc81ed073e11c410a81d105761172238c00500220a7c188832706d60c5405a80b7036e030408d821d044e074c097822f059a04e40eb814306ae05342258157010e091c04b8251012a078c1e5845a88df002c0048015001e001c009800500220d241a58311064e0dac18a837507c20f741ec80b5016e06dc00681e703d6009c05e80c1035a06740cb827508da03a407880f9020204241d681d1042a)) (q (ReplayFast.packedGroup 3 0x8c404381d706ae112a235c009002a001c009834906960f841ee81e703d6009c0d6819d032e09d40c68265030205dc0b6846d049611ac0ad813d02a2051a236c009002a000c003801306920d2c1f083dd07b60f640f381eb08da117c07580f301f6040c08581130236048c09681370282052c0aa846102fa09840c4827103260664232846903c2119c0e882bb08b911a600480150006003c1ec82f305ee072423481d088cb002400a800307b20474232821705760742236c0010016002400a8003001e0044173828906260f6c1ec81c10386071406181f303ea0324066846d01d203c407c81010212044408c81d5044a) (q (ReplayFast.packedGroup 2 0xf6c05a80b7036e079c0f58027017a02fc060846d026204ec0a2814f02b205840b4817302fa09840c482710326066423581e1058a0ebc16081f105060a040cd81a7032a09e413981ed031609ac1ea826303d205fc15c817504b20ffc0b5825103ca0adc0b1839f03c6056c1e5815108b6051c04a813d012e) (ReplayFast.packedGroup 1 0x2002400a8003000e004c0028011050a0a7414f834906960c44193836b062a0dd41fb83e107ba))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x12000000000000001000202001000044211000090000000040001000002000260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12000000000000001000202001000044211000090000000040001000002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x2830d0021)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x200000000000000000000000000000002000000000000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x483d70029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x2000000000000000000000000000000020000000000000000000000000000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b60 : plus l z d 60 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b96 : plus l z d 96 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
      exact peel_all [125,253] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b62,b126]) rfl
    ·
      have b62 : plus l z d 62 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
      by_cases h_88 : (∃ i,(z i).2.val=23 ∧ (z i).1≠(z 0).1)
      ·
        have b88 : plus l z d 88 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 88 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 23 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_88)
        by_cases h_24 : (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1)
        ·
          have b24 : plus l z d 24 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 23 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_24)
          exact peel_all [49,177] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b24,b88]) rfl
        ·
          have b24 : plus l z d 24 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 23 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_24) (eq.mp a))
          exact peel_all [5,6,9,25,48,66,100,103,120,124,129,134,138,156,169,177,192,253,256] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b24,b33,b50,b51,b60,b62,b64,b67,b69,b78,b84,b88,b96,b126,b128]) rfl
      ·
        have b88 : plus l z d 88 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 88 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 23 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_88) (eq.mp a))
        by_cases h_24 : (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1)
        ·
          have b24 : plus l z d 24 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 23 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_24)
          exact peel_all [5,6,9,25,40,49,66,100,103,120,124,129,134,138,156,169,176,192,253,256] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b24,b33,b50,b51,b60,b62,b64,b67,b69,b78,b84,b88,b96,b126,b128]) rfl
        ·
          have b24 : plus l z d 24 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 23 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_24) (eq.mp a))
          exact peel_all [5,6,9,25,40,48,66,100,103,120,124,129,134,138,156,169,176,192,253,256] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b24,b33,b50,b51,b60,b62,b64,b67,b69,b78,b84,b88,b96,b126,b128]) rfl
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
          exact peel_all [5,9,13] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
        ·
          have b6 : plus l z d 6 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
          exact peel_all [5,6,9,12,25,40,66,100,103,120,125,129,134,138,141,156,169,192,256] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b20,b33,b50,b51,b60,b62,b64,b67,b69,b70,b78,b84,b96,b128]) rfl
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
          exact peel_all [5,9,13] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
        ·
          have b6 : plus l z d 6 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
          exact peel_all [5,6,9,12,25,40,66,100,103,120,125,129,134,138,140,156,169,192,252,256] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b20,b33,b50,b51,b60,b62,b64,b67,b69,b70,b78,b84,b96,b126,b128]) rfl
    ·
      have b62 : plus l z d 62 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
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
          exact peel_all [5,9,17,25] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
        ·
          have b8 : plus l z d 8 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 7 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
          exact peel_all [5,6,9,16,25,40,66,100,103,120,124,129,134,138,145,156,169,192,252,256] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b20,b33,b50,b51,b60,b62,b64,b67,b69,b72,b78,b84,b96,b126,b128]) rfl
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
          exact peel_all [5,9,17,25] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
        ·
          have b8 : plus l z d 8 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 7 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
          exact peel_all [5,6,16,66,100,103,124,134,138,144,156,252] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b8,b33,b50,b51,b62,b67,b69,b72,b78,b126]) rfl
