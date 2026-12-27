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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 39729766433)) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 16084282273381965851) (leaf 56007327)) (.fork (leaf 57842559) (.fork (leaf 52615184480) (leaf 42548682827))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4210995)) (.fork (leaf 107211444477955) (leaf 139104396091565))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(monoC true 28 10 (by decide)),⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 53328528777241))) (.fork (.fork (leaf 87421576536091) (leaf 56318661)) (.fork (leaf 113811198713999) (.fork (leaf 475457037097) (leaf 4588029))))) (.fork (.fork (.fork (leaf 54225993848) (leaf 55794309)) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (.fork (leaf 4489677) (leaf 138005018599635)) (.fork (leaf 472101184289) (.fork (leaf 40133852209157) (leaf 68725987057693)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 4391291) (leaf 452503003883)) (.fork (leaf 467537224469) (.fork (leaf 673) (leaf 1143928535577249675705230409806)))))) :=
  ⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 96211495673899)) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (.fork (leaf 123710025097375) (leaf 4276597)) (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 102815008776219) (leaf 28039358603267))) (.fork (.fork (leaf 54696447) (leaf 132505178579145)) (.fork (leaf 97318390046765) (.fork (leaf 51809779796) (leaf 55450203)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 57285435) (leaf 56367819))) (.fork (.fork (leaf 124801751244899) (leaf 62127843418129)) (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 43756789853))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 53926305)) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4374827)) (.fork (leaf 137996964618299) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(monoC true 20 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 49796268086)) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 138003407790235)) (.fork (leaf 70926889525313) (.fork (leaf 85216110829595) (leaf 15940131898786537499))))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4489613)) (.fork (leaf 4440533) (leaf 55614063))) (.fork (.fork (leaf 53565813) (leaf 921101138278652443468940214356)) (.fork (leaf 4424177) (.fork (leaf 57465681) (leaf 132503030849709)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 130307497500845) (leaf 56548065)) (.fork (leaf 54663675) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454))))) (.fork (.fork (.fork (leaf 4473317) (leaf 42334217707533)) (.fork (leaf 53330676293661) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 16516610251866202171) (leaf 42686259806)) (.fork (leaf 70927023349823) (.fork (leaf 444985893593) (leaf 58203051)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(monoC true 11 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 457201197817) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 140203907735727))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 58384725))))) (.fork (.fork (.fork (leaf 140204578660475) (leaf 70926889607261)) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 4972718) (leaf 53330676293663)) (.fork (leaf 57105189) (.fork (leaf 35737416622125) (leaf 85218258542619)))))) :=
  ⟨⟨⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 443643552467) (leaf 58022805))) (.fork (.fork (leaf 53823291506) (leaf 4588017)) (.fork (leaf 57613155) (.fork (leaf 132503030833297) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4456905)) (.fork (leaf 16228415060087103611) (leaf 464449839883))) (.fork (.fork (leaf 29138736029701) (leaf 129207986053219)) (.fork (leaf 448207512287) (.fork (leaf 123709085556881) (leaf 137997098901619)))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58384693) (leaf 52212482138)) (.fork (leaf 95117218521101) (leaf 437334549187))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 4473335) (leaf 58399683)) (.fork (leaf 70927023611969) (leaf 136901614297269))) (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (.fork (leaf 473577759523) (leaf 56908557)))))) :=
  ⟨⟨⟨⟨(endC h 25 true (by decide)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 48856629288) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (.fork (leaf 140204713140347) (leaf 4506001)) (.fork (leaf 593) (.fork (leaf 4276533) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 4432411) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 458812007165))) (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 52883652708) (leaf 455456154355)))))) :=
  ⟨⟨⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 57449295) (leaf 123709622493385)) (.fork (leaf 16516663028425121947) (.fork (leaf 132507057627309) (leaf 56531679))))) (.fork (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 55401045))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 5014110) (.fork (leaf 96217938911367) (leaf 54303183)))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 58186665) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 57645927) (.fork (leaf 569) (leaf 4497955))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 54876693))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 70926889607285) (leaf 124808194449539)) (.fork (leaf 55253571) (leaf 139103322218701))) (.fork (.fork (leaf 57088803) (leaf 67627146567723)) (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 45501833335))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 443509318355)) (.fork (leaf 58006419) (leaf 4440573))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 140202833862815) (.fork (leaf 4530727) (leaf 123705863954577)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 136904298930377)) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 58384685))))) (.fork (.fork (.fork (leaf 4522491) (leaf 51944013910)) (.fork (leaf 454248047345) (leaf 629))) (.fork (.fork (leaf 16228362279233740827) (leaf 138004616012003)) (.fork (leaf 461765157637) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 445254361817) (leaf 58383297)) (.fork (leaf 70927023743073) (leaf 85214231765019))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 653) (.fork (leaf 67624193450011) (leaf 53942691))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 4596271)) (.fork (leaf 56892171) (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 4456953) (.fork (leaf 139105067163771) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(incC true 9 19 6 (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4571537) (leaf 452368769771)) (.fork (leaf 123709890928845) (leaf 70926889394241))) (.fork (.fork (leaf 85218258313243) (leaf 67627280851043)) (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 136901614280857))))) (.fork (.fork (.fork (leaf 53331750412365) (leaf 473980461859)) (.fork (leaf 4473301) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 123710025162911)) (.fork (leaf 53582199) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 470758843163) (leaf 136903762026697)) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))))) (.fork (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 58384669) (leaf 4407803))) (.fork (.fork (leaf 4268551) (leaf 4506085)) (.fork (leaf 55433817) (.fork (leaf 24740957888517) (leaf 110510650499207)))))) :=
  ⟨⟨⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 435857973953) (leaf 121510062301261)) (.fork (leaf 57269049) (leaf 4260225))) (.fork (.fork (leaf 4243739) (leaf 16512106102483017787)) (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 476799378221))))) (.fork (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 132507191861423)) (.fork (leaf 48185458718) (.fork (leaf 990414902064898750246649135120) (leaf 55024167)))))) :=
  ⟨⟨⟨⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),⟨(monoC true 9 5 (by decide)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 452771472107)) (.fork (leaf 53002939) (.fork (leaf 467805692693) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 460288582399) (leaf 138001260044443))) (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(incC true 2 4 1 (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53746059) (leaf 54428711542787)) (.fork (leaf 40133315338245) (leaf 4473289))) (.fork (.fork (leaf 16223910910703919227) (leaf 56711925)) (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 132505178579089))))) (.fork (.fork (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428)) (.fork (leaf 42414448713) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 136903762043081) (leaf 80823165411331)) (.fork (leaf 16512158879041675419) (.fork (leaf 56498907) (leaf 124802288148579)))))) :=
  ⟨⟨⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 133) (leaf 54483429)) (.fork (leaf 4522487) (leaf 478410187567))) (.fork (.fork (leaf 131403384971311) (leaf 85216110813211)) (.fork (leaf 16084264681195659291) (.fork (leaf 136904835899593) (leaf 55990941))))) (.fork (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 442032743119) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 57826173) (leaf 134702322065461)) (.fork (leaf 466194883345) (.fork (leaf 4424081) (leaf 451160662759)))))) :=
  ⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 8 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 70925010083873) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 16512158879041937563))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 4456929)) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 51272843340) (leaf 4440549)) (.fork (leaf 55417431) (.fork (leaf 1178595087880760525202285363292) (leaf 53188935)))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 57252663)) (.fork (leaf 950815326183454880137596502112) (leaf 120406925860891))) (.fork (.fork (leaf 119311039013061) (leaf 16512123694669062235)) (.fork (leaf 56335047) (.fork (leaf 5014111) (leaf 54319569))))) (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (.fork (leaf 54628696190) (leaf 55810695)))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 4407707)) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (.fork (leaf 140204578791547) (leaf 4473299)) (.fork (leaf 70926889607277) (.fork (leaf 124808731320451) (leaf 50467438656))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (leaf 4972590))) (.fork (.fork (leaf 467671458581) (leaf 70926084087873)) (.fork (leaf 679) (.fork (leaf 96216999387271) (leaf 4571553)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 118210990497927) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (.fork (leaf 13745036271621) (leaf 4424137))))) (.fork (.fork (.fork (leaf 16476112489837125755) (leaf 56695539)) (.fork (leaf 29139004497941) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (.fork (leaf 4440541) (leaf 67627683438643)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16223858129850556443) (leaf 1188499817268455151218130681952)) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (.fork (leaf 7147429601283) (leaf 70927023743041)) (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 441898509007) (leaf 57809787)) (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403))) (.fork (.fork (leaf 133605898084451) (leaf 451026428647)) (.fork (leaf 137996964552763) (.fork (leaf 4473337) (leaf 139105067032699)))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(incC true 7 14 3 (by decide +kernel)),(monoC true 28 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 50064736314) (leaf 55237185)) (.fork (leaf 53332690001999) (leaf 35736342749209))) (.fork (.fork (leaf 57072417) (leaf 56154801)) (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 443375084243))))) (.fork (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 5218508)) (.fork (leaf 4489713) (.fork (leaf 4374835) (leaf 4243741)))))) :=
  ⟨⟨⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 7 (by decide)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 67627817787491) (leaf 62126769446957)) (.fork (leaf 461630923525) (.fork (leaf 445120127705) (leaf 58219437))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 457335431929)) (.fork (leaf 649) (leaf 139104664461493))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4407755) (.fork (leaf 4522395) (leaf 56875785)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 7 (by decide +kernel)),⟨(incC true 9 19 5 (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 58384737) (.fork (leaf 138005018534011) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 88521357615247)) (.fork (leaf 58039191) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 54429248413699)) (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 57629541)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 132506252353737) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 58384705) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 135805726941411))) (.fork (.fork (leaf 633) (leaf 437468783299)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 99517815234611)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)) (.fork (leaf 132507057823917) (leaf 56515293))) (.fork (.fork (leaf 54499815) (leaf 7129)) (.fork (leaf 85218258296859) (.fork (leaf 16079760531812474907) (leaf 458677773053))))) (.fork (.fork (.fork (leaf 657) (leaf 33538661785629)) (.fork (leaf 980510172086854270676569718796) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 109410601984131) (leaf 56924943)) (.fork (leaf 49259331630) (.fork (leaf 4456849) (leaf 841863304062557166928214392852)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(monoC true 10 4 (by decide)),(limitC h true)⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 39729766433)) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 16084282273381965851) (leaf 56007327)) (.fork (leaf 57842559) (.fork (leaf 52615184480) (leaf 42548682827))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4210995)) (.fork (leaf 107211444477955) (leaf 139104396091565))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 53328528777241))) (.fork (.fork (leaf 87421576536091) (leaf 56318661)) (.fork (leaf 113811198713999) (.fork (leaf 475457037097) (leaf 4588029))))) (.fork (.fork (.fork (leaf 54225993848) (leaf 55794309)) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (.fork (leaf 4489677) (leaf 138005018599635)) (.fork (leaf 472101184289) (.fork (leaf 40133852209157) (leaf 68725987057693))))))) (.fork (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 4391291) (leaf 452503003883)) (.fork (leaf 467537224469) (.fork (leaf 673) (leaf 1143928535577249675705230409806)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 96211495673899)) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (.fork (leaf 123710025097375) (leaf 4276597)) (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 102815008776219) (leaf 28039358603267))) (.fork (.fork (leaf 54696447) (leaf 132505178579145)) (.fork (leaf 97318390046765) (.fork (leaf 51809779796) (leaf 55450203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 57285435) (leaf 56367819))) (.fork (.fork (leaf 124801751244899) (leaf 62127843418129)) (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 43756789853))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 53926305)) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4374827)) (.fork (leaf 137996964618299) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 49796268086)) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 138003407790235)) (.fork (leaf 70926889525313) (.fork (leaf 85216110829595) (leaf 15940131898786537499))))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4489613)) (.fork (leaf 4440533) (leaf 55614063))) (.fork (.fork (leaf 53565813) (leaf 921101138278652443468940214356)) (.fork (leaf 4424177) (.fork (leaf 57465681) (leaf 132503030849709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 130307497500845) (leaf 56548065)) (.fork (leaf 54663675) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454))))) (.fork (.fork (.fork (leaf 4473317) (leaf 42334217707533)) (.fork (leaf 53330676293661) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 16516610251866202171) (leaf 42686259806)) (.fork (leaf 70927023349823) (.fork (leaf 444985893593) (leaf 58203051)))))) (.fork (.fork (.fork (.fork (leaf 457201197817) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 140203907735727))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 58384725))))) (.fork (.fork (.fork (leaf 140204578660475) (leaf 70926889607261)) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 4972718) (leaf 53330676293663)) (.fork (leaf 57105189) (.fork (leaf 35737416622125) (leaf 85218258542619))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 443643552467) (leaf 58022805))) (.fork (.fork (leaf 53823291506) (leaf 4588017)) (.fork (leaf 57613155) (.fork (leaf 132503030833297) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4456905)) (.fork (leaf 16228415060087103611) (leaf 464449839883))) (.fork (.fork (leaf 29138736029701) (leaf 129207986053219)) (.fork (leaf 448207512287) (.fork (leaf 123709085556881) (leaf 137997098901619)))))) (.fork (.fork (.fork (.fork (leaf 58384693) (leaf 52212482138)) (.fork (leaf 95117218521101) (leaf 437334549187))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 4473335) (leaf 58399683)) (.fork (leaf 70927023611969) (leaf 136901614297269))) (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (.fork (leaf 473577759523) (leaf 56908557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48856629288) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (.fork (leaf 140204713140347) (leaf 4506001)) (.fork (leaf 593) (.fork (leaf 4276533) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 4432411) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 458812007165))) (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 52883652708) (leaf 455456154355)))))) (.fork (.fork (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 57449295) (leaf 123709622493385)) (.fork (leaf 16516663028425121947) (.fork (leaf 132507057627309) (leaf 56531679))))) (.fork (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 55401045))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 5014110) (.fork (leaf 96217938911367) (leaf 54303183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 58186665) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 57645927) (.fork (leaf 569) (leaf 4497955))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 54876693))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083)))))) (.fork (.fork (.fork (.fork (leaf 70926889607285) (leaf 124808194449539)) (.fork (leaf 55253571) (leaf 139103322218701))) (.fork (.fork (leaf 57088803) (leaf 67627146567723)) (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 45501833335))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 443509318355)) (.fork (leaf 58006419) (leaf 4440573))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 140202833862815) (.fork (leaf 4530727) (leaf 123705863954577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 136904298930377)) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 58384685))))) (.fork (.fork (.fork (leaf 4522491) (leaf 51944013910)) (.fork (leaf 454248047345) (leaf 629))) (.fork (.fork (leaf 16228362279233740827) (leaf 138004616012003)) (.fork (leaf 461765157637) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)))))) (.fork (.fork (.fork (.fork (leaf 445254361817) (leaf 58383297)) (.fork (leaf 70927023743073) (leaf 85214231765019))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 653) (.fork (leaf 67624193450011) (leaf 53942691))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 4596271)) (.fork (leaf 56892171) (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 4456953) (.fork (leaf 139105067163771) (leaf 4596271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571537) (leaf 452368769771)) (.fork (leaf 123709890928845) (leaf 70926889394241))) (.fork (.fork (leaf 85218258313243) (leaf 67627280851043)) (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 136901614280857))))) (.fork (.fork (.fork (leaf 53331750412365) (leaf 473980461859)) (.fork (leaf 4473301) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 123710025162911)) (.fork (leaf 53582199) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)))))) (.fork (.fork (.fork (.fork (leaf 470758843163) (leaf 136903762026697)) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))))) (.fork (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 58384669) (leaf 4407803))) (.fork (.fork (leaf 4268551) (leaf 4506085)) (.fork (leaf 55433817) (.fork (leaf 24740957888517) (leaf 110510650499207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 435857973953) (leaf 121510062301261)) (.fork (leaf 57269049) (leaf 4260225))) (.fork (.fork (leaf 4243739) (leaf 16512106102483017787)) (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 476799378221))))) (.fork (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 132507191861423)) (.fork (leaf 48185458718) (.fork (leaf 990414902064898750246649135120) (leaf 55024167)))))) (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 452771472107)) (.fork (leaf 53002939) (.fork (leaf 467805692693) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 460288582399) (leaf 138001260044443))) (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53746059) (leaf 54428711542787)) (.fork (leaf 40133315338245) (leaf 4473289))) (.fork (.fork (leaf 16223910910703919227) (leaf 56711925)) (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 132505178579089))))) (.fork (.fork (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428)) (.fork (leaf 42414448713) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 136903762043081) (leaf 80823165411331)) (.fork (leaf 16512158879041675419) (.fork (leaf 56498907) (leaf 124802288148579)))))) (.fork (.fork (.fork (.fork (leaf 133) (leaf 54483429)) (.fork (leaf 4522487) (leaf 478410187567))) (.fork (.fork (leaf 131403384971311) (leaf 85216110813211)) (.fork (leaf 16084264681195659291) (.fork (leaf 136904835899593) (leaf 55990941))))) (.fork (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 442032743119) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 57826173) (leaf 134702322065461)) (.fork (leaf 466194883345) (.fork (leaf 4424081) (leaf 451160662759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 70925010083873) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 16512158879041937563))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 4456929)) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 51272843340) (leaf 4440549)) (.fork (leaf 55417431) (.fork (leaf 1178595087880760525202285363292) (leaf 53188935)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 57252663)) (.fork (leaf 950815326183454880137596502112) (leaf 120406925860891))) (.fork (.fork (leaf 119311039013061) (leaf 16512123694669062235)) (.fork (leaf 56335047) (.fork (leaf 5014111) (leaf 54319569))))) (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (.fork (leaf 54628696190) (leaf 55810695)))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 4407707)) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (.fork (leaf 140204578791547) (leaf 4473299)) (.fork (leaf 70926889607277) (.fork (leaf 124808731320451) (leaf 50467438656))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (leaf 4972590))) (.fork (.fork (leaf 467671458581) (leaf 70926084087873)) (.fork (leaf 679) (.fork (leaf 96216999387271) (leaf 4571553)))))) (.fork (.fork (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 118210990497927) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (.fork (leaf 13745036271621) (leaf 4424137))))) (.fork (.fork (.fork (leaf 16476112489837125755) (leaf 56695539)) (.fork (leaf 29139004497941) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (.fork (leaf 4440541) (leaf 67627683438643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16223858129850556443) (leaf 1188499817268455151218130681952)) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (.fork (leaf 7147429601283) (leaf 70927023743041)) (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 441898509007) (leaf 57809787)) (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403))) (.fork (.fork (leaf 133605898084451) (leaf 451026428647)) (.fork (leaf 137996964552763) (.fork (leaf 4473337) (leaf 139105067032699)))))) (.fork (.fork (.fork (.fork (leaf 50064736314) (leaf 55237185)) (.fork (leaf 53332690001999) (leaf 35736342749209))) (.fork (.fork (leaf 57072417) (leaf 56154801)) (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 443375084243))))) (.fork (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 5218508)) (.fork (leaf 4489713) (.fork (leaf 4374835) (leaf 4243741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 67627817787491) (leaf 62126769446957)) (.fork (leaf 461630923525) (.fork (leaf 445120127705) (leaf 58219437))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 457335431929)) (.fork (leaf 649) (leaf 139104664461493))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4407755) (.fork (leaf 4522395) (leaf 56875785)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 58384737) (.fork (leaf 138005018534011) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 88521357615247)) (.fork (leaf 58039191) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 54429248413699)) (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 57629541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 132506252353737) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 58384705) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 135805726941411))) (.fork (.fork (leaf 633) (leaf 437468783299)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 99517815234611)))))) (.fork (.fork (.fork (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)) (.fork (leaf 132507057823917) (leaf 56515293))) (.fork (.fork (leaf 54499815) (leaf 7129)) (.fork (leaf 85218258296859) (.fork (leaf 16079760531812474907) (leaf 458677773053))))) (.fork (.fork (.fork (leaf 657) (leaf 33538661785629)) (.fork (leaf 980510172086854270676569718796) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 109410601984131) (leaf 56924943)) (.fork (leaf 49259331630) (.fork (leaf 4456849) (leaf 841863304062557166928214392852)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨bLLLLL h ori sub fit,bLLLLR h ori sub fit⟩,⟨bLLLRL h ori sub fit,bLLLRR h ori sub fit⟩⟩,⟨⟨bLLRLL h ori sub fit,bLLRLR h ori sub fit⟩,⟨bLLRRL h ori sub fit,bLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRLLL h ori sub fit,bLRLLR h ori sub fit⟩,⟨bLRLRL h ori sub fit,bLRLRR h ori sub fit⟩⟩,⟨⟨bLRRLL h ori sub fit,bLRRLR h ori sub fit⟩,⟨bLRRRL h ori sub fit,bLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLLLL h ori sub fit,bRLLLR h ori sub fit⟩,⟨bRLLRL h ori sub fit,bRLLRR h ori sub fit⟩⟩,⟨⟨bRLRLL h ori sub fit,bRLRLR h ori sub fit⟩,⟨bRLRRL h ori sub fit,bRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRLLL h ori sub fit,bRRLLR h ori sub fit⟩,⟨bRRLRL h ori sub fit,bRRLRR h ori sub fit⟩⟩,⟨⟨bRRRLL h ori sub fit,bRRRLR h ori sub fit⟩,⟨bRRRRL h ori sub fit,bRRRRR h ori sub fit⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451737702101558333454,120139825651574157971472,984185451792022408108281874,120139825651606370488340,868114404279976009485094935,3961659608259595000986059673644,127596536630518583347,8451416384296620163173814326,8451416384296690531917991992,4586521565243456971681755225444324577368,122368679916897112170,3922040688347417082706274947179,36775956588,38923702381,43219193966,52884050031,53957922928,54494859377,55568732274,56642605171,57179541620,58253414517,59327287414,60401160311,64696651896,66307461241,170744811642,64987767122505624289470203400315,65205646987271490447110798676092,1901354979454,1907260625023,69233787912823995723732744212626,127989809984170758292,70363060031578063471875343061150,15624128417435821,15575371702440110,1038482444534174224814257,303476245283290184458277117,536111751634637981537409972668829957,1761687081222,122688147720,146312696073,170726461706,150605435147,145238757646,146312433935,162678575376,54766539025,35846829956394706189898895317700298533867797,118260847290719539479,121467608145554379037,121503834853592469791,8153984033592630577723019585,8560440773122258826367439174,38067121897598018521905897207672277835813213,148461097363,146850484628,91719977986751634469926901208583196203020626432411,227086119396426811390888049851883537073957956595371182210707027919043957985710,1840079802799,959924146214113622600290737,7986184332011929575622807986,8119166172169538784840487351,89162127092199144606650601701643293897115918668218,15324652449206718,1797660381633,1803565961666,15320253865824707,37808897559263344393583656522289607,1031704150026294503215562,1798735696339,311057201673539447808240220712296157653,148997968342,126769088193474859480,1846523040218,1852427899356,121503641340619854301,1834710438366,15126698479161825,15478992077165028,1028742545615871454319079,1025495918658898573234664,1022249291701925692150249,15223485031092714,14634074856264171,14682453367886316,337644682622688423273093138116352283117,121467801659600867822,15474204284391919,15421421283807728,125940452402005905909,123125328636371276278,15131114779873783,69235813989854400959545846600185,119089606531404501498,126764729727234609659,576414187111359264798192038539530751]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 19107351653659995873462265915936924958853246979071694528512539393542085704629708076242116105791598900623189846259393463855909783977914711265584880979218653961377360016208595032294858474070564022818584358787798349620917403135156166193595511469840507753036636488091659591708013578461228816548535226619220896582319655698690076271206873921434401208945843167030824888409203393610178949586310639873465500281294177265360482916866407658489006131147130832155443847287795577345968927568226929472170348163376299024606462260932478214659726259919023935494752762628214208026242078419699765364618751470903144501968464814270735393315490928288983468549870060874666899600098593164595546154190779753608609836482906390893852285083133894683539301116146845140311264235616119438956132955382097272777049577134386128229667146960942487303194651903195412401420298551742770038703888531739276552166030105831834973529859558462419864656470662603961136536218468656181382198077796516095618522014075396302044313254953297868054292679636362733763054801379983447130285390118604472094287850644875984199597290054889760589956533009562054618788081692107669163881556868592656472084124521213534693368677645783906491141721761717089075028861733884938878879178017295264490288765101087991388083732489970816386473751514005152941553174888783292540426915958384550966542324200861375712559813836801628076193281043332789967867876536173754401842654528969863631497890100804015251973693911433756617393404460266596584959360090028965665826954987447188461149019617463554409927080705664687888448339714184281941351290443131076132990339413714624193076861068772138961818500228748763915765088984587436580419627739681699469576341394034742329693989780316615189113483958000707832398391681641783723547011576133914545050850768429847122987577269214020005893646361433914182142383416476235179387428773121091031046481200334694758942130277244251276011024133054576106161439556432795578861082476930882078474567769618566561851040141427063896726785619940331966946560832924408553769620934838724393394173150329958120402404984682544851803410681226574698807581078357346817357558245809569605591398285474010666184779071736220349512982054961607693434770801082860375667847617301382280175498231559257682450547970128903557251643285425604281052421443838982107729066815727634956734422630070746333153309249056529901837756528368360400387847342696020122796602528210400310216994125571192700864800186747202002392607736252873946304115960878854373839773562379441739213715789157746408095168683540468653962183927939987586434666714167342606215155463973837537728401928906102787709928238360819906338542767738717973383404418160717162979423703181326011955631389425996457719639370515361032513632424638879801252698469151539146239187498447866963661682849859103201597095792750703731251300450323314657188890966781649251012630698332156715217610255152068962364379451535491678642407924615542038079927467146394600028621487210580675376986444868259506646752664277195704038660440369525662315193365528501054596843051797145345457316734996936792271533172695543405586098921686977139537697432704881856404274262017238160052938826966785037184824738757271596102312113934540509827505234296280281106586495312856266)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4721985020816235739213540194724495856129,70581075010332554258768285504006,147386044947,4615343940339763719919879950868,233954594239396469999098677474010075679,147386438176,122296565148254540324,127161046494980149798,128386126751916298816,8451413137669663190292730435,1041729071504341245629002,121503834854666342988,126764681347112178253,124314230557874655823,8451413137669733559036908112,20402606689,8533844405090736984523903586,1870148244067,70581075010332608579074835452521,120674974606304744055,69235813991036703948119510979196,4736615763168766612058005986942802563711,135576195715,69235815202176403069772645077637,147387617940,121900248380509000342,4736713942984869075854294350433337348759,54762345112,334986226591506927531424716490396045984,46710264481,148457951906,1038482426519775446143664,36997412994932236559293698757726903,1845984662224,1038482372476579113145041,1845986104018,1857798705875,220668398865741642719013741211863618261,730416145139295398599856786899428540779917382645846747,1031694024579704590013151,1393956765705762571727413052665206011335398,35977519652940279118522797627867062012580590,532374232392669761392716737023152879,8451637450077511537241461491,128386078372599272188,6099014170770407037699248777100269079316802237246117415093971600613900334240542,6242849656619801826059110841330722108900053548280669512075192228480647698682661,6121629813199486433975059966399751955366161533083827046596385070222363641090855,4575714142308998702820921643830,25963385847162481027968570221171512,6140626952840067545429594599837766296201571137985331992795651669866744115204923,123918058931033346878,4912455596463784758257938600767,303472702211391326654403396,303467979844908465599124297,69235813991036703948121926898506,8451637449356935600889205579,37970849813664483375029323816407884,38620193939783666787487944146785103,1742373334989781466008896011809123764015952,3961659608259324778411347678033,4912437462133768681051288769362,3486156430305742534773857850196,4516266421989107470946063881045,4753999269073784576075503768406,4753999269073820604872522732375,3961659608259595000986596545369,3961659608259595000986596676442,3961659605898141536976525071195,198068764628744099781425390340964422492,4120135278462438794664872776541,4753999269073820613668615754590,4753999269073820613670764811103,4912455596463820795857493037920,4912455596463820795857494086497,203386325649000752713786837833012024162,27585315112239720600590357585597283,1355837163944598288945404687440527431439205,1367954215628293306848358864592994739488123484989821806,8451637450077511537240413042,1810011362165,1810548298614,1834173502327,1881960846200,1894310384505,44785719597174923942692205560664954,44461379309302662587322272380752763,44786076203709068153779755927016316,4736716620114328340358944851130610750333,342953480047288922475410613373931754366,348270392030428585967025841615053132671,578212002633638396551788109022761856,578212081861802091551879200240178049,42513178522738456154167635582194562,43486734183713736334517103643923331,146312958852,4331965884616523138721411773764789703559,346276550036751212157670131024632615817,42269433000960491897992718200411019,145238627212,145238889357,43893650181148394655126076870431631,150605960080,45516064608692549449367529447625618,147386373011,147387552660,42594209048568778996280188279067542,36723439874639479528638573882242536914817943,125539552712201343897,126332283006326477722,69235813992955435547764557419421,2496253717708709410742713279189512689942129306342303,123125328637445149601,4571900057289818050750850008240311964579,127989809983096886180,8615846824533484254498001829,123125280256248845223,301819652241782613457116206974009190088104285099,301819652241782937975669865400735973245198603183,4542657041382540230140409335880746472369,4542657041382547483695327023655794906035,2528407556556816422045627440797785062862188213015477,124710789224084607926,125539504332078912440,4586521565243464228630873813984763253691,125503519518209741756,125539552713275216829,4601143073207005451210001295472451392448,4586521565253371375722615702271308927939,127125013299914675141,127989761602974454726,8533633080181671171888518088,119053577583770801098,119089610778836276172,35977481770104490161776920918995731172398029,7991968198422224904444122063,543245722782470828136485242307449810,120711007801370219477,120674974607915553751,36467496354649912642805484809692501476742106,8100778310805555430850565085,36483881088327079429238472460357376935793631,2447661063330048514261707169988515966855513099670499,362234426820674038155536112635136316389,364892882812243869901343726755697005543,367551338803813701647151340876257694697,2858492187330795069477096149300215629386732,44461062378515766234219331624276974,304413576891686011279253352534727824369,38620203875944978200125131056845811,212692056859965926241804784798297756660,40729594281769217737377141439009781,40242836263157023957909402906170359,3005544026357473576047363135114132470993913,3049100169323353699370675084865398802060283,2967432401262328468139465179081774431310846,341626037210632003495782772102167860223]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 459979169284229495687473183408450653879919611193613721938652572605482994594864877592410285061025377954957147274573246810708601749037915843508890383655177244848634111043353044631503259724718800146393466650667027543412312908753075065183505775242157573652534759870088687566653816364190026064112902770482806989091700283911549798003446540210658441150115787441241429570452889306329095587110186242061560912424743893984835534564920156671907753675573493126547767655634362969738264850076632122245009266638431684329032984930600575497446384898125582941018094377307831050854760813752088206228426567692364479406272460812806633848698431102405763942275254129520871551405600567246529436163328475748162197805905477788607726589740813008043396207257289662481147843184139651874895014346081942313003340772769346860295159249679694223971900865996268129635415480867066064763764255975986954134920867839475894112012392518937887435065172967007150812004285831657715450540503308769582429133923921123053502261162086980085235889885389791283000230130448774107645727507393407393541383298083951935261189915594350147954538242999672219628416488868339545176781584090466460760833549374484686323649472485151733022321046591102335721815886297560969526915005925597295133288499467540551549869274834460065661276065108723480309732488542329971703770272520280912647550373110659971104715455501212471202000067731205312163098165729285204921838065292687489618113573741101803902895387270426500571357418302331918220426245331821766006095865251664551139124730865014932186620759063317688299925009375882906365396760216528727459141340246788374723077307704956707459333015489041397133522760518743485703164627615328167334115556649908633870173613171947787447739145508829128804631218677918189085793694745485377075005883712763626633788129478879915326884603516077485021489830176902121562335755005049177203654350045305359425735808833136582452178326621253162879914928699510518286851392588038616199554822630749544765896173274403387156315464829991216565266792657441890850649018222327291288272608757065122632378249566260527221974305094347156055091208963675523898878887098631941091809370214615590254946703546454347271095142332734145004758260299087373692306662725029535225705692647996997819375358217308951307429059599365049045255228458804509614761626752773672413511381360495588461519479103940664693155205290472750954069357007709640308822900068162313216585466032788908294183529077437699073146358195427001542045996860839201612860947531801929507865027637564916137706908213238048627536010497302957811628399112261137537946430563854196531748854266121615253455063545000579889666006989291605771017465466559001893514497844578122590772285295876464588319382555951400895227489975916823462698455171440192478907691480662172706851701508157102086335563062874440734721700134944307648835121325397717917979500909926313842153522675669445946946761689228487215664951643895608748981725762502525088209534113443747260591730574659377918651017023670469526026997631758394025003132281265409175043726381907899575152556520002591324313398127689918658338636318029947629171937708621594784456761683776551446103644920582670852172555458326443862402303151741443174123720055179442385549241327664579608919865316241489246927239646255696607918597148658903202844036721321360635752522766528976381435447704589484147634128762216438455717673294520937523479796920141402882078641539460057353888372392300139654520140590716256208195194425578235507542514679449750352515225333693094215676595339132948292990553947531291143448182380229978281544154312754883279669294762204954910876778457246608441242847217441558070417907844548984146589862499781288614997137473213935858036452021089861897)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2814936044283696096257799260093623957001217,2923821084786334027067485962253016234267652,2923826401698396404566079134471789784667143,1366734175297402195261932015607700364071945,89161948669901344293439142774753027651331595310092,7991961705168306560635376656,69909253375505328485190044750868,8533844406189608695457747990,69691375927705657841269740213283,35977477782177113891785483189301301286638632,1051738321682768973370416,8615847119681389467405227060,565232676908339335781865885956936788,2414407931172433460730649663585242562062835322557527,1051739150345117590459482,4736713131391332170481079675160967386209,168648703903226267409763872760942752521554420126353782314084,35977481769942230884947707555599755115598958,35977477782177113891785482612840548983215217,2415138681991098910810517937542326241702542296847480,162077288181225239088250290956923725305212200412584431686777,4586521565253371361702729918281860060291,35977477780797880323330782547177343681664135,11419337388782862133433679385254827665741583497,359576782283967649014792691971842217099,3353857270562387700770109290438896990509962694302849732414217999312771493800380502900839566,2415138681991098912189751506001601730393378329302162,4586521565401924166416975551269754967187,8425041082045989695397926036,1038482426519775445095578,8153984328740476376199304347,70581019603985004606715928286371,1041729107541934894617764,4736716620163874957330856627724289184936,1048517509358860717888681,69909257002875335211928843457707,2415424210763712664900197061250953437433021163738285,8507248038050211569595913393,8507248038050141200851735731,4736716620163874957330856627724289348790,69909253366503371418209307628730,578212478032840907416926284342531264,2967432401262328474184832146917868686906562,570911751599765191739505286534173893,70581019603985004606720223253704,346276549967455585358185401227994862794,212692056859965925798992848436161451211,406687451196372053745221999655640839260972667565591016515667504993339264777522212082893,38803182552382542878616891758654970504025294,8262800935152471970232407247,528804409460183296001569242201822418,1742373334989484360400353018312877483136211,4391781955663803750406031209049205347541,300704261041001860051793166270275207710902424791,94017303240874187623720959104145949752459698901946896305788130,3971572804703540149990449222898,8615833542823565050775147768,8451637450077722649916708128,1390409297877916981880997959618962815896732666196211576604824871,32453915510864520979688439368881473,32453915510864815857366645963199810,10876822690042651923340872773788626654939255027765353548551387452741,25963385847162776283964542435726662,40242836246231324739686424162866503,2463369306513233416667734053349855175618135320532298,1742373334989484360399319946590558835086667,32453885830526723620927572768200013,26937060408415727870973357081531726,21128800569944797930400708189839449888114796640854873424,265862232723678548598811133839222773076,32454083905769155516305810110485847,128386126750305490264,578198365717096877491838188718495065,8615837084598515163938788698,554506273035526762797588609878529372,771894695271926665600055896165110238664608898889577197650436151553556583775,6364974125737283752326003724122080292025245000686029839516576555194799502759266,559878120757253355600389289494287719,739981020164367098475315085114092682236245019194409928071378859147158197618,774324109985996943881590430284783160887641737439929771569867579684783494538,4601143073355558255924246928460346299787,570896480361783624690214555511231886,200602295933807877158779142698305857785722914379153,6446390438482355623969961732126332802876612191243039107212344352637639723160983,48990582713594545582215954244276987983862187996388420657997067817798545477057222044,124841914769433542761540433517673216558477092527130342261973297327312387422828371460068774,11196286375336947703620743047585561302916437418,32453915510862602248077800548439468,69909253371225737901083247809966,124841914769433542761540433517673216558477092527130342261973297327312387422828371460068800,8262800934413441773003249115,315253780724689562353957003780616698855164879501988886715292085277820592201307833091845634885337246837874297556538850,315253780724703001642629092399509515148536625336765628595714029759984655795577593246805090550775503311651368582878700,20655856813138534913603087104962062367527640916869092845,1860308493751239785592362865811277724603573518064543951001915741753417617668937203,6155232508262548950561733184798073000852373215417459676660,96928670046232152921380373558746145397546970284344501005609275355473731033710937366270997207514626154924947436234464017528802851582769746612251365322064455112191]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 17635858266056625022830281643470754360356561046096563140269625365860762676579917269923872132948317466660441692729145521648117281336429117370027844921996685094780537696701102772327350901188932540141065558018035178175895453764115503518650813365234706510268970151809644750101149176722313880743460014366919912704990015697223832778048374872132351866615133985413858293741190583769756795431354993658466298132736078406314108311364689100574018738864278255488281531088068471259519626276736209060830529719172374700889197760001878803631114085057029520712294968775946462349858159892668888744202450671712521155312564768323458502771986844129262672232964861070129274169423241311301120239589122105346213416218493365635759885299827578714621514064228828597921776210819995338232861208148061788260352134220009919326082311938590251165311651215778030664489537464839478958043811509909649392813172313486757645645044838377451587873234406802032384041622517519302956825071460180812140792824673876510107336211915837995089503345008874106260151669293890288476507339338847144631467121372444540651137918796053082432466676883337269210568616489344307639088736485854560861382675091542995494618480906116871516660019169979809902526407592514866624406760468054532491913892824807632054372618795869214600068680204950885669633430521385922217653784579048210268049853305511569459308820355988188320281849210671301353938073697982405002909909122841138066692609292457893196223424439774614785754419119493890551304822961223537730857182395679816402623217221689558410487117529971389369744734704098723149752157548742531438372437317341691843935131310669201545968788452373352932348146244356519058191044695790114846239694466241222196143451036870627331855200923091054462201640426218128407556754900742139488531083410572710799723338551284930312850403427750620196273445058245615693081380299806915997035132268388485962406746159539674664542643028460788901317194640703474131788425550173723388782707700042779669674202010284465978185198595821407601304385902067801800120993151385986319983994678753540043667975084634899919953031093750141499164351313661831209666564859319454497985967120526377381187659126436708782641149411228977613639976518609146649581731767632909321659756662521483528414107920864934488607178339871046220583032903786794667958835085019516435962292966379579168139968230347747187084481714770336527747065879196814057492868480674158568583120441908397536103329033341894113296226815097617843451242720667498748270448703465039776130383088378033456697678180423616681625097040334200403603907843233132586306362877126949537524745944449861172820055126969033791700300065414350962023042437636525609227003638232829846912351574537879964174116102950800435422918093746066079729584169935805458583742104401869560614706707382665445642745636995361131302335258773682912832016179091903609526941150541878352198931555081576473089199880389792880979421752082850100228779701707994983492687215839441905793466706781409357527225908113056916056597300436212562597575888712505197832688103411456237296405054505841647638136471305977077576991658848721087605227448696934601358985068273367049085095995526827985308958617969157407504465129519217144259665102366285334451103117612928466476239721655421480546184990450128626409440906432735804398261177545752907749725281269156522165856609877915221216369358975993179014116)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [40242836246230734317731287641003638,69917103882853906500916520687233,170080262877205878569321622952171165685547887749194129137296039087636052572300366451232453174820881695342940878988305275944308745945516971650,48977501823362532398586798868216072818276751876356104547596446119950841245063026308,8580824120673823474300124660319180020863753527964464898898796293797757135851148783695347058644953698265429115588941445,366235586167684747241524321279865750218073685666402461860239100381873316441505279513892684653374707452408794378201631095284405894,373681720600138107460118695309546883210700836015312125514261384411844223273991090513267615919767660420932061790451494203223545479,730042505424988686621409036672413765584715422274484571431944824264887211656,5568291553405621275526619008666844486306585564513531173367461819970096126726083322127682108582395390520771297637077980809,52141868039476187065841263506274483859344341337603181312096163770285241429848594059,8497327381918729018885585631840026103223828941742268742249997515889438184713076676042285660739210829401714542501795468,8497327381918726778320624432242186074141860038128882608597061744654948621064311738834366093233247096026825010352068240,70980021320426797011281757531718944772978385162143097922927276233345648633953767391107952519300493093985817916360626378385,3353963145839120261631778764115739351471351806822357292146924562857465404019462362923898525,20179914781753025256308332985629552010063358032554858144,69610105912828956851753584995776556986848859844501815787600119286559178150766556000722588611079318035446108478697294108334,1038482426398829167842993,35977479111486407678588674061751723462071987,406687451196372716366791184884065712586869476334073713169403122197005444867951681443508,4736716620163884628737413544757686572726,11419337386788046385995905067534283300813936311,2472506591164674526294786343505337370932452396209849,126764632968600557242,69017936546041208619382311556795,37159860451945310204281440874632892,2923821084786264702425285980942224156890816,2923826401698247851761364888823406310561474,212692057493833540087807610667524331203,20771574463036098654976681659602629,3010980567886529650049082850984933853370055,4778957787686570279692798909293020052603125666776692720651850358256082238859200311963209391896630610205662087461958587980951164617,32453915541088109462127916481746634,8533844848983805534306932428,786912895322542932229871424977576455312912316806309896927090943412284790477,52311041187692310550923016688609014304853005369832060551361621765395588897742886614,6446390438590208574675022860953338102978151172741627546789431711200960953030363,6446390438482271700827106713416306321923382351900131244542266463564134766188255,1355845140367337525993043236665739724330720,40242836246231619959664596085020388,432609939246916965597328193451031278427381927194565477866759194544233710543985684092650,532374113550425989996183958428161771,162077401921128885741340152958872471186845817359661470422768,423078719986291304201134007275988829064966483384237110778520984012537578588045976901363,432609961481713080451975872416340826875174556219041403242910077482543941361356251436789,776974380594695104606787904471168587059874689578939735237941196970998732534,4671455130719536327180437921804642853696959785571735731172215138070561950990856998609271658571202302454493303126331521256084575993,2415138503574247622696872427866416458265766639277825,8665784696534799070376175843862030795259745104002157154363329835577299600747965829007052191603674084390395634813867778,227086230619795392432067359551313084064415158741884707210454605204566764001027,2414410741082662029201439871601556380259405950719748,265862476112590163722935971660000827144,6384875891277244159191278014448807204735670200745736002622361873380619738781449,319696209941879256575540157601354782475,294727530651391387434782125057996317146363303694,69691375927707477293315879180051,1041729053478947349436183,1071212344515200343678070363868852430911417815016160649636449095761867723034413604142750761083811912934997404784408,265862232723677339672991519210048067369,362234832429248399612668788736179443499,90989360950785950474512507482334849019524135655224,2967424424514961720572660952206643135911782,265862232723677339672991519210048034663,32535322501045829548710212323907433,1071090422117569024845287033501881260834511649318166759193590013241283917592814116880488414928947822460108600874868,8207183557138646914501285749,27720648895878063055626667773544788500188892622031082446449363874752862070,20254773994821084484846604725540966086344038615076673399,11465926178686348967739307406543122293825049154502127892011795191672,8262797686615782008771680121,11465926178588269253123890519608188084087424531047250129675345827706,20254773994821106262918087665602627742318923044335228795,227086230619795392432067359551313084064415158741884707210454605204566764001148,11725915897737782447591769446304108023801735521779815251076878276477,37212286064125713933346910029256391810717566,227087887038918622167376343892720030550523747008038028103227844210380475832191,39520867449552859422323539499880677120515914607063968933701494894452810453271313479200311040335454001461021385287403865777711412779007]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 158140406791416385204007439638152400933254943010681662026162385988266590557753652867966102523413046389049040760270218066448331795706861807715528794203259575761797459964983948862293464838417847907089146838009364669677037746131185116875302963158191901853811440033529658415350731342430505277019915651508394580791359616235585790501620242005366927500711565116014600841813895087751241979840955751748635580664118913054282295717715844570385148117015087632055016135985132904413615612575559010161785133696610283059566237587469071595142120870560271462075403483319580931752525553124265709736367907871825294510044665600226537977548986998806252703040185316385611248693663386620729736308405013589814323869714238165883704262395046621027993924611634959707874231351046717818091597276489688558901619471981071186435085401619715763986562813435275143571518728641742371418117359874903144913929280402922997081992810124097213990188354356271614192714065165191172818322477951119447139163080369525701611307863244400645285874698877688691521107096418540266938905666441598708306408205136327484140386778147842456993859868581944882429531572502418305714185170544961170190005616800619128225692079049620572699011706600799364685284324215400990244922717487906036963825280257090019574041967333548824425547810856912676147828847644623967519991916569889448653147919589784805114623310620017313562848240072223500341530048783870958735487880392072983725502883858942820300817807648688528486067922157174316559293313480559114980252513918702255554522679461231338432250320755776207231394455178580968743491298521603986796827356266837088552206279661796869085355394727053786689427108155862629835296808902085350767477013596420542206807864400498641179363354042384886698400039816295049640174472721064090955927740905316367374961275657514245340008768269498945903639586245313853584871155658028448358020489320060638567187733243261595090219811829527398477641268972936281688354448645383922546102858354782453748983798213346180309661165681462099992327152044997252536330613798894066519493290834834258887705771879540572610596198533630329246631817164226154333719242311102972743248911049184580476930495665435939534842811799672552269106225304152990924991264855120655528487706967209039948764659089430566646344288740430038961886768491280876135109968629855742227079800366459297272992459630347906497903048064281446687511825142097646507089145618517404127699179320116895659379739097978228250062813185778161494832867475446756611203320630577530670585800816880314406954191283738695849047389120936229798177152139864770825490549269298265926429333800168392836684996711003023483446696737311553320128751075682843075388458236324156541157935639204160458150662816111705664265166410397495345203775848493647034052468380644231714963438499930777842331821403550122752676509847464554223229806032514081597370387100452965555155341332084506501531417664255291414690688832533322438305262214813916235770850799148512610327475015647885164950207694929091397413839388539130042258250602586544033470594041925206143651933228825533970097542424494125308924760837935837948839768573140826444650844486372090693830360141162603678305140116103364672)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [21156323096134954358421533565350724084518907842649184489225350133993427555627118245142528260897700743884091500898688960665616,69610105912678613443926242170608557954653124573260491973946078593640281420340071158843441416178888822926299452671344613401,1037271408925626100938181839824221936428690056365023039825439149888847434657357990733702990388104254263098320459811,8497327381973826746106079952497814573025544962182973782959102042392601298647902634432775614040410981778273689111992364,162028362063821177297879331993982585872334482673469189363758,679723090015334628360182984456401914832346870668047816087471949092824748469030714118122477690134317843373937800615986,1037271408925631569064993797354032867684257850418436422749016382919938499083874015616200988827912313046040878094391,334986226650931677965757479439770064953,4736716620441197704647174095287043135549,1419776809398579577685517950708556854889503891840877536422436664277967218439036184678561408055463568692017204920735918123948814997568,149240342974212392945546271849359648354665561971195892601496437688335583066895484028228348460276516714947750917664873503317599621804013492295,2447292387116410474926630374973287837325404401670219,3005544026357473582090368649492814261753936,578212478047348017252301833633568849,15239647180804524336792326574397364574360467080459470449558412361846745204103862917204,38313239094111395236626066630860337257158753,409467113500832090871171931739723008326700377803809969403377935968043156709389233133667,3544436488123013331947620019468971244650547647583985511098976430587041982988342919142938736,40242836246230733957379544970729586,4473117186291441982633596929545649606658649019416484233346239486263566025160883014362911067193592461053839153618718285796103788689,52141868038040583385788825512528362639468089510059412803990951025454320101309388948,1860296733616489122279996846110575847902970356423453363677502573937211406878349463,40242836246230734317731287372568728,38483127565707433666557306588250206309946360126583947731886173095248765145791050754792176823577929341675098970409,10873574467198349063817520832937343647518797700730157952124533709172,32453885830527166613062892896098677,1071090422117569024845287033501881260834511649318166759193590013241283917592807469685744962797182177041956588329343,48253156467909177434860443988189198671854385617615289103150649319576242974893200388434775020647711497488267581824,50056837171479481353879565086523409508878909815176878763853848785712979506181219673014895851407213861416793643393,2463368503621071389123249312162703929561112492743043,165313915768185587711695431230445578423824372359690379696517,2582558971696161420705753609051602061098499492510886778469892177321079495331000246108410503537299456329167200895803431308,1037271408925628014782566024959655762368138784283717723848691181449729307206638599442577289842037074837128215632272,35992595756868471630725904132329974140082578,8581056645086112082106522148137042431405234756577570249329332332364158343259527508477173865803206016716226485148555678,11419337386788046475119125415344358490304682401,2480175772450376772682591687742778215140878360615331,173312598803537546104189202967353131700378893046982119335734068297674159295818137743197274694999815596896159805279087414275578285,70296016036545283392705206072961908505534383792319244502346583696735292881790678878749831591164781826845931559611418122671,575864963371377006923407928463656723672580127946751988036158598180827314160008712485435315932929016494281600718659187508353458,1419776809398579577685517950708556854889503891840877521598334591814403765348835688125444027183440508500743860391193301796068528331189,2582558973650791053825439656282406818642579419773813883531860238553708559804030381692775274583818711634011244461308352952,2496252290461016704782832220902657328357093618588089,38483127529861948402917526360840899936496541288667940706535331923326079131854711660427188351207243608635996215793,366235586167683514425671675344714713447042189983060664204091568366483341773425952115031889268539054067503973018223571120272022004,8497327381955476513605728434230446580768968800756485752032212054690043924198607726414778806815997586834751352222095861,11630811622594155595318849127452682308952141618955795931865992262489125001673182175414637162349017236760883256486067987888210361979083254,170080262877205878569321622951419485263946833131305092101768764520523980276586838961836063765376763252696453554171065114311037699494087072247,1419776809398579577685517950708556854889503891840877521598334039674696022103462956166465801140753490387525938070934669633944364882424,67572549368250258387302615814173648259538215349223383224934840290395582707165994401950808690204363341187520897923590232569,4565710717466383537118237086519882784359009630235949340769281435787986981856117420183262206556594728396711407732059183883604826618,7991968493083681950412151291,7989550346296547512709913084,167569791112900429510562255334440992851189325097441488378365,45615444409196546320797350550578702916584642563654486000364049068499992399920352882118481977947017211835810962915448603122175]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 148375386699894831917158225359187446766933766459372650502169378254711236000318638187453982267706987401521273049641602134791112466830703126736308612629227878275390124185784632567988359421338281210258643902443325213313324378491230363500952348228362836430161483940112983395169864632988650298512583726107837836686850174989419344723046387807238757029891193512675061685823289236681832979722407175548715156414140327997379662011681614029059808432806328060961645422304326711984074206443006267473724266744900469623273309408344969704773374659878842043267648401904692812832003022664692856110060939416161103376874387048163097500172922281488672879234219813806416821806946011998628070594905475278986460661193346615841982179899989491650312918368049996772322160335910719632077249892518850268251817955847796964200739102584032179147428781295486169259290844657385874115800807268028206751569048141790657327074416666676659391797721488608378548747120158711384005719575603755309536996316858167606060524725033267587676034690553928384394480514993416471433349234358680865222221913217850516007905919008113265503180185830650797306082572952011179012844482272079418064806792531042107157316438336623703317887354219850986389317149919300661725776331829556802190157341503724752602363873885084640323726306102977946976436326208558398419241808761416128393075195271564485817180909902125784724614463637209108712017386134417092397759643494456886774864512043669866820908882761678184713091569072884660027398287823833034560372725749229206766519520779493720622515534839219792406701830390473908229985504718904472075642469405641261196050313723915329256139199413130610819030008122532905177238990622159196246432779002212846926280531412511088461204500368850144717333973465522931757067639823581224586801591371824734799896711584673679944613596395185588931048520931038953056432592540406008952722314088189923391200739043166264723147862656207160170751188454811750046807851141797836977190058327747615176787933438247479471791813036761444302923989806928728964597330352952598664699586024495476588750885715250894834472060393864621544720569380662512560544554418505006041773593216784462572207660901926372625411721529350774639185807110130512085002354261198541865847171020641820589772721476666392266962610321344907340837207875318941486126801533519857256063020156620561621275984584080106023030026313846352929440083154167893717245195555189330414061473247628720103576114533136796592263722554598217824391949373370498697298627327716796312192081599225684184331457629195576954141928434783813151441993795934050084517311578353802816014490161264426424115355799891418930983542071764788544759208998414722626905127194193957915311778745341501001289455925084090219227467606683921038215580739694343598708948415747345283746144611242357432233409351161609866286085159057828067423525805725227581730225674955257354718835347408932300564851623338943106599879475250583875142636576779272163833601393271462408227422926414500274670811513166875751156997743671838756638386044371837100069682404496236864492077848274682805273331453226510341785215772464522031232419933503746868904135099535021857929713877439765337)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [68034393828069802145367664430391455184315231766505181064920020878216045486509192083915613058169629817129039311076474329600,167569803085521842525318961259027147298683100577357579262465,8664785908253403306223440298168886862860941406368440067768658197442039439243302178640959881208500097373047957695339013,294816711862090774195564560788113681930925480454,8248602217803986619543742937111119942044786660324148787338454348359694003031862894880966683353567858176545600248584713,70981926160411879884582422922599521180556832000970261035160847953445187086282514131748653357701266050104251854412667001354,21156323096134954358421533565350724084518907842649184489225350133993427555627118557352961704940422617842083769879280184564235,21156323096134954358421533565350724084518907842649184489225350133993427648415300017442022451743023344978650410915283148577293,1419776809398700634194195450128501258417009474970189933089110383672029383473684970508962113188709168470851094532865724402357825018383,4671455130719533863653081781047970969754262942735362102780160907537450816714340901523378158599593662778224165299187019514252466705,19784839101655674714924449805125863190295765884216646163,68026460479632722787827796682767949990972718124733936185978345909076650787339325467504097743340434550290299699345752168981,679723090015334628360016077874157749099482331625621639329440029632536185279172250048773286239879429889919223693679127,1372731728796880318550525995699740553984387075692603452858407453,575864963371377006923407928463656723672580127946751988036118151676799343072187089308626105514314413864223028110871200266295839,362233777743949010906398364196523874851,69610105912678613461845841413819312240925663167455952546323804005939359816257491085494237028146339516300960480555316648484,20188924577049503322964019501718101238610420918420347429,8664553383841161742626217620531985200199547973914203973068186417281779294615580356244602374436584144002143200068344362,4331965722297821560845017370500500921132,109484326517523168738676968302784842461948864101646595899890619,993231538413450905674294972757121159702953021456758138839901902953048123992207970568036413602730324999041880005629,265865153430275555696502343445772344319]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 75264089735790813417683474933906756656526559934481817317704433263916376614013232567713195928796174332273788886959117529330403709125276437887406488009441591635262835105924908018707777955384025358380303737158205260161100852419088116122456032111008690541568724182909801789628010354987173870308396283821765382983136239003317602572568344269747916399659422941095532360055395236877527557371724209706838668726736595613621624703823085993337020439327500532464033031431880424648438555194970120356031768007002843434598911312618304275547796330098046216647469642524378484628132999330746030839111093699143642093395574518303382130628530000298583643331401346839012472542373849447203475938564480918808696908569774719297949773942874273988367178465209940534766162933126114676686410502261162016857511040846579900892177187756640493802043871404459973274060896124353031973212743026914226062306486601801884801447163912361702423463954921209260202214424715662067245784920700746983663802165462010029162005298546020639527044727706139608224347608388330324665022646946745841187136553831645311623294279062335777488372680512573578559745720429766559236607310201322979455440150734744429277120186779610285016756249942461542120420946358186037436053235758030957589994268944107639616307935080973882434354849914421675898958110747784949105351479637149923542341927126986860818257925966153373383492901825290942410871664589532287365213650396328319320071514884847895431951734821413502451002128420332331303066226552838022469493817996629009774423716603875144439700862137515377901103011248222067458676639819953533746749174764896879188633254055005396893176635081731390838814320138988971412694268383457917879178927857041293312373257341846215570685842713088857705761488016454152357181382968560464735476986229836257158117977657707432997907889799070689676329733907006968699786161076272306903636696860139515600638109990052219694178529264131868953515165479796559170791787815909830904260297532673784014137471047762617413778094161099237868091614156094655861041453972032892319192707474388428102304182417861089490077663501609404842683101615956929158145764207722605485489660091519630146472755920857852154804609844108392777517393991104095876731247812129169706945869285881387777203987839247653806789474421300144368249511203838215212731509338273798047829229606290494579020575053798516715107464014123476535563786955167848062937091561699307316190325511684817220963620776900047018067300827485127350061569261740246910822812099625261135553581475010844940093242486091279528968058865740606205463199270802562464309954500721855328827431030872065066658549888332668873043575801530561172943143283754707100509324960305564863539214781236879797446322975820095311948299436205776296770689461000680047358184235124094855768036347431472352141274692740662072092329331475942159693728690157210169844974603698758366376673505226610199776484898452959537049472242186293007756414785300526744054132210239789531186429162314337832701290230273148078386)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4697647403547601098954607749058781448363332842765679340063600418540762938684525916542797831023262400195435950]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 431 s6 7168 (Replay.Compact.unpack 431 7168 5599123608460583287149713012577196247572933123090967774656045914293657082200452273321986793055644796976311687916998239242802104467690462210316996981012800149655913824822730709156090330599220299225796585481845576314747935819433034553802497579262528539884874490659144456472787523974897731504906792671391139374702015492948987392239651484338283151485437020202697728264517719340469629945709222766519841402391135184306376936902171370625692839552723553468418325250311322388934387240707243463067406742072489471589504947787710334151020088936583466062864228704511903422858685429476766927503595509382286066391573999568170373020929027074831369497176096739473719223440506552238315898346748345944191205654579827164458971173563035991514187425304054102516942460645309160078441256689963662695583133678082991669871997683518155150074278641871124305991718852574229336128738966791596702219830282248762024184296476249729278549486626237636303400333119048626229706987850413228708889030394255625143650517358917351523064786828788928043838205415300601571157016502688175784921480496638415677763900707753269958054323557180229250132450325009464273432121639668491651730000422488886262624506304691320918051947747839557615947808715932523826906492633030577988512918062269947722241511334316716942982982795629039140459305168384898485000291518458561352251719633981416025383598284906383819270630822650681064754470957770343494037137769192116229026598462098925099192371624631388392693867141115261086192915295997635852376988824865694033196691864245925626669031058867080215362904221798512448132175462519325012733518717895736686687666819908385345260255788533970183006038456100042308641069480252999713640212865687905556564354071721253759949101128802417794746722124211518680991420326430058148008897879772222547831965202080704482121308330130882725380350387653499126932924328470126396630769801862495962321610006450944259769211233290520356822358364599341815082759389085683195605168638765931223650120641005783530742445630463787832411948492238818650938236328046445095482886353917733221836856693850101368126282346283617375358520808199048799991431515041174628075667707089610307522175520885653506000160606319058503387699752688745636727174271970089737099983891573841531484976978256515005737328490105520784274550651844785577971868477204081060249528155771352347819754887717831336572584390527490111195544171489790530583579997487468656265515646140783116230087088596287130586738678)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119410592241661899874042875720916786556781921752247255810250311299362575090216 := by
  have h := step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))) 7598
  rw [show get s7 7598 = 119410592241661899874042875720916786556781921752247255810250311299362575090216 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119410592241661899874042875720916786556781921752247255810250311299362575090216)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b33 : f 33 = false)
    (b49 : f 49 = true)
    (b50 : f 50 = false)
    (b51 : f 51 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b64 : f 64 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b69 : f 69 = false)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b96 : f 96 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119410592241661899874042875720916786556781921752247255810250311299362575090216 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (119410592241661899874042875720916786556781921752247255810250311299362575090216 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=66 ∨ z.val=99 ∨ z.val=100 ∨ z.val=103 ∨ z.val=120 ∨ z.val=123 ∨ z.val=129 ∨ z.val=131 ∨ z.val=135 ∨ z.val=138 ∨ z.val=155 ∨ z.val=156 ∨ z.val=168 ∨ z.val=173 ∨ z.val=181 ∨ z.val=192 ∨ z.val=227 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b20,b22,b26,b33,b49,b50,b51,b60,b61,b64,b65,b67,b69,b77,b78,b84,b86,b90,b96,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
    exact eq.mpr (j4.mpr trivial)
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
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b49 : plus l z d 49 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 0) (portPin (p:=z) (d:=d) (t:=l) hp 48 0 ins (by decide))
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b60 : plus l z d 60 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
    exact eq.mpr (j13.mpr trivial)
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
    exact eq.mpr (j14.mpr trivial)
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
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
  have b96 : plus l z d 96 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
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
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  exact block27 (plus l z d) result b1 b2 b4 b12 b13 b20 b22 b26 b33 b49 b50 b51 b60 b61 b64 b65 b67 b69 b77 b78 b84 b86 b90 b96 b113 b125 b128
