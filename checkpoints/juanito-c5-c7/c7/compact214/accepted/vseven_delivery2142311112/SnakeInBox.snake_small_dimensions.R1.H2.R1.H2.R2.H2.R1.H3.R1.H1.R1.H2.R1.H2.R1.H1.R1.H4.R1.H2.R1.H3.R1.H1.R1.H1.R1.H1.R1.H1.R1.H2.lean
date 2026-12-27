import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 871577492225609516479488393248)) (leaf 443777786579)) (.fork (leaf 54893079) (leaf 99517413531813))) (.fork (.fork (leaf 4456873) (leaf 34636696870935)) (.fork (leaf 58186665) (leaf 136904298930377)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 1178586625400023222798062420060)) (leaf 464718308107)) (.fork (leaf 56515293) (leaf 124806583574659))) (.fork (.fork (leaf 5218508) (leaf 68725987057693)) (.fork (leaf 48453926946) (leaf 139104933028021))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 1049843277505555235159850156072)) (leaf 455724622579)) (.fork (leaf 55794309) (leaf 117111747322053))) (.fork (.fork (leaf 4506085) (leaf 53332690001951)) (.fork (leaf 39192829977) (leaf 138003407855771)))) (.fork (.fork (.fork (leaf 4424085) (leaf 473711993635)) (.fork (leaf 57236277) (leaf 132505178579089))) (.fork (.fork (leaf 54155709) (leaf 85216110829595)) (.fork (leaf 53823291506) (leaf 140204578857083))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 990414902064898750246514917392)) (leaf 452503003883)) (.fork (leaf 55401045) (leaf 107212249784323))) (.fork (.fork (leaf 4489627) (leaf 37933755179011)) (.fork (leaf 58384705) (leaf 137997098901563)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 1247920940039705215139034103928)) (leaf 467805692693)) (.fork (leaf 56875785) (leaf 127008827564131))) (.fork (.fork (leaf 53746059) (leaf 69825364418639)) (.fork (leaf 51407077454) (leaf 140202833862815))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1084509830362490931464203714614)) (leaf 460154348287)) (.fork (leaf 56154801) (leaf 123709085524113))) (.fork (.fork (leaf 4563499) (leaf 67624193450011)) (.fork (leaf 44562194537) (leaf 138005018599603)))) (.fork (.fork (.fork (leaf 4440451) (leaf 476933612333)) (.fork (leaf 57645927) (leaf 133605898084451))) (.fork (.fork (leaf 54532587) (leaf 88521357615247)) (.fork (leaf 440421933773) (leaf 792339658304644127970357018656))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 935920755438411884356153589818)) (leaf 450892194535)) (.fork (leaf 55073325) (leaf 102814740275227))) (.fork (.fork (leaf 4473257) (leaf 35737953542169)) (.fork (leaf 58384665) (leaf 136905372803241)))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 1198399711211152762293703704676)) (leaf 466329117457)) (.fork (leaf 56695539) (leaf 125907840344261))) (.fork (.fork (leaf 53401953) (leaf 68727329169461)) (.fork (leaf 50467438656) (leaf 139105067163771))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 1064685864255900868649226977326)) (leaf 457335431929)) (.fork (leaf 55974555) (leaf 120409073868827))) (.fork (.fork (leaf 4538755) (leaf 62129722466349)) (.fork (leaf 42686259806) (leaf 138004616012003)))) (.fork (.fork (.fork (leaf 4424165) (leaf 475322802985)) (.fork (leaf 57449295) (leaf 132506789159081))) (.fork (.fork (leaf 54352341) (leaf 85222151577731)) (.fork (leaf 434381398715) (leaf 698225385127853240133640929290))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 1015176725534081272640691126410)) (leaf 454113813233)) (.fork (leaf 55597677) (leaf 114912724066449))) (.fork (.fork (leaf 4489723) (leaf 53330676293657)) (.fork (leaf 58384765) (leaf 137997233135739)))) (.fork (.fork (.fork (leaf 4407727) (leaf 470893077275)) (.fork (leaf 57056031) (leaf 129207986053219))) (.fork (.fork (leaf 53959077) (leaf 72019286728707)) (.fork (leaf 52615184480) (leaf 140204577906811))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 1129071441495734758279360872520)) (leaf 463107498759)) (.fork (leaf 56335047) (leaf 124801751244899))) (.fork (.fork (leaf 5014111) (leaf 68723570810925)) (.fork (leaf 47245819920) (leaf 139104127393965)))) (.fork (.fork (.fork (leaf 4440525) (leaf 11545476112387)) (.fork (leaf 57990033) (leaf 135804115935383))) (.fork (.fork (leaf 54712833) (leaf 97318389293101)) (.fork (leaf 442032743119) (leaf 841863303177095435342177665044))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 911196409186092210184163819568)) (leaf 448073278175)) (.fork (leaf 55040553) (leaf 101716972740661))) (.fork (.fork (leaf 4465183) (leaf 35736342749209)) (.fork (leaf 58219437) (leaf 136904835899561)))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 1188499817268455153417691201632)) (leaf 466060649233)) (.fork (leaf 56548065) (leaf 124807926014083))) (.fork (.fork (leaf 53205321) (leaf 68726792233005)) (.fork (leaf 49796268086) (leaf 139105066770555))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 1049843277800734667185862017064)) (leaf 457066963705)) (.fork (leaf 55827081) (leaf 120406926319643))) (.fork (.fork (leaf 4522489) (leaf 62126769446957)) (.fork (leaf 40132468775) (leaf 138004481400955)))) (.fork (.fork (.fork (leaf 4424117) (leaf 473980461859)) (.fork (leaf 57269049) (leaf 132506252353737))) (.fork (.fork (leaf 54319569) (leaf 85218258313243)) (.fork (leaf 54494462076) (leaf 140204713140347))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 1000319630567095617528907464724)) (leaf 452771472107)) (.fork (leaf 55433817) (leaf 112711552868493))) (.fork (.fork (leaf 4489697) (leaf 53328528777241)) (.fork (leaf 58384737) (leaf 137997233119291)))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 1252872095844639916863203786938)) (leaf 470624609051)) (.fork (leaf 56908557) (leaf 129207851311203))) (.fork (.fork (leaf 53778831) (leaf 69826572574823)) (.fork (leaf 51944013910) (leaf 140203907735727))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 1129071441495703231432567619656)) (leaf 461630923525)) (.fork (leaf 56187573) (leaf 123709622460617))) (.fork (.fork (leaf 4972718) (leaf 67626206978075)) (.fork (leaf 46574649350) (leaf 138005287166179)))) (.fork (.fork (.fork (leaf 4440493) (leaf 478410187567)) (.fork (leaf 57826173) (leaf 133606435217507))) (.fork (.fork (leaf 54680061) (leaf 96211495673899)) (.fork (leaf 440690401997) (leaf 792339658304644129070137147424))))) :=
  ⟨⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 955748349207967563039883952259)) (leaf 451160662759)) (.fork (leaf 55237185) (leaf 103915459813421))) (.fork (.fork (leaf 4473289) (leaf 35738356146207)) (.fork (leaf 58384685) (leaf 136905641205941)))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 1228113899115955198964373258352)) (leaf 467537224469)) (.fork (leaf 56728311) (leaf 125909316427875))) (.fork (.fork (leaf 53582199) (leaf 69823350956079)) (.fork (leaf 51004375112) (leaf 139105067245805))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 1079557465668652625655670014100)) (leaf 458677773053)) (.fork (leaf 56007327) (leaf 121510599237829))) (.fork (.fork (leaf 4555177) (leaf 67623924949019)) (.fork (leaf 43488321625) (leaf 138005018271867)))) (.fork (.fork (.fork (leaf 4424189) (leaf 476665144109)) (.fork (leaf 57613155) (leaf 132507057823917))) (.fork (.fork (leaf 54499815) (leaf 87421576536091)) (.fork (leaf 437468783299) (leaf 742796666782183246296282071052))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 1044890913106887354177939357734)) (leaf 455456154355)) (.fork (leaf 55630449) (leaf 114912858316945))) (.fork (.fork (leaf 4497955) (leaf 53332555767837)) (.fork (leaf 38118957065) (leaf 138001394393243)))) (.fork (.fork (.fork (leaf 4407779) (leaf 472369652513)) (.fork (leaf 57088803) (leaf 130307497500845))) (.fork (.fork (leaf 54122937) (leaf 85214231765019)) (.fork (leaf 53286355050) (leaf 140204578660475))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 1158785629363652716749034520660)) (leaf 464449839883)) (.fork (leaf 56367819) (leaf 124805778268291))) (.fork (.fork (leaf 5021876) (leaf 68725718556701)) (.fork (leaf 48051224604) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 4440573) (leaf 29140078338053)) (.fork (leaf 58022805) (leaf 136903762026697))) (.fork (.fork (leaf 54860307) (leaf 97318524526761)) (.fork (leaf 443509318355) (leaf 871577492225609515379708264480))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 871577492225609516479488393296)) (leaf 447939044063)) (.fork (leaf 55024167) (leaf 100617059377319))) (.fork (.fork (leaf 4456953) (leaf 35736342732825)) (.fork (leaf 58203051) (leaf 136904835670185)))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 1188499817268455151218130681952)) (leaf 464852542219)) (.fork (leaf 56531679) (leaf 124807791796355))) (.fork (.fork (leaf 52822711) (leaf 68725987057749)) (.fork (leaf 49259331630) (leaf 139105066262651))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,(incC true 11 22 4 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 1049843277800703140339202981928)) (leaf 455858856691)) (.fork (leaf 55810695) (leaf 119311307415701))) (.fork (.fork (leaf 4522421) (leaf 62125695688749)) (.fork (leaf 39729766433) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 4424105) (leaf 473846227747)) (.fork (leaf 57252663) (leaf 132505178579145))) (.fork (.fork (leaf 54303183) (leaf 85218258296859)) (.fork (leaf 54225993848) (leaf 140204578889967))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 990414902064898750246649135120)) (leaf 452637237995)) (.fork (leaf 55417431) (leaf 107213323526147))) (.fork (.fork (leaf 4489633) (leaf 40133852209157)) (.fork (leaf 58384725) (leaf 137997098901595)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 1247920940039705221737177612408)) (leaf 470490374939)) (.fork (leaf 56892171) (leaf 128108474212521))) (.fork (.fork (leaf 53762445) (leaf 69825498701903)) (.fork (leaf 51809779796) (leaf 140203773255855))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 1129071441200555326253214793800)) (leaf 461496689413)) (.fork (leaf 56171187) (leaf 123709085556937))) (.fork (.fork (leaf 4972590) (leaf 67626072694811)) (.fork (leaf 44964896879) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 4440469) (leaf 478275953455)) (.fork (leaf 57662313) (leaf 133606032564323))) (.fork (.fork (leaf 54663675) (leaf 89620063739907)) (.fork (leaf 440556167885) (leaf 792339658304644129070137081888))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 940910596906454227163330347068)) (leaf 451026428647)) (.fork (leaf 55220799) (leaf 102815008776219))) (.fork (.fork (leaf 4473269) (leaf 35738221977645)) (.fork (leaf 58384669) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 1228113899115946189564484649072)) (leaf 467402990357)) (.fork (leaf 56711925) (leaf 125908377215173))) (.fork (.fork (leaf 53565813) (leaf 69823350956063)) (.fork (leaf 50601672770) (leaf 139105067229307))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 1064700371882249584611865968782)) (leaf 458543538941)) (.fork (leaf 55990941) (leaf 121509793800269))) (.fork (.fork (leaf 4538825) (leaf 62129856897103)) (.fork (leaf 42951385169) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 4424185) (leaf 475457037097)) (.fork (leaf 57465681) (leaf 132507057627309))) (.fork (.fork (leaf 54483429) (leaf 85222285795459)) (.fork (leaf 435992208065) (leaf 703197093815532109814848192524))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 1030033819615609698666218192928)) (leaf 454248047345)) (.fork (leaf 55614063) (leaf 114912858284177))) (.fork (.fork (leaf 4489725) (leaf 53332555702301)) (.fork (leaf 58399683) (leaf 138001260109979)))) (.fork (.fork (.fork (leaf 4407735) (leaf 472235418401)) (.fork (leaf 57072417) (leaf 130304007577645))) (.fork (.fork (leaf 53975463) (leaf 72020360470531)) (.fork (leaf 52883652708) (leaf 140204578398331))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 1138976170883411369896697168012)) (leaf 463241732871)) (.fork (leaf 56351433) (leaf 124802288115811))) (.fork (.fork (leaf 5021748) (leaf 68725718491165)) (.fork (leaf 47380054034) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 4440533) (leaf 13745036271621)) (.fork (leaf 58006419) (leaf 136901614280873))) (.fork (.fork (leaf 54843921) (leaf 97318390276241)) (.fork (leaf 442166977231) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 911196409186092210184164016176)) (leaf 448207512287)) (.fork (leaf 55056939) (leaf 101717107974313))) (.fork (.fork (leaf 4473219) (leaf 35737416622125)) (.fork (leaf 58383297) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 1193447346517305449837751713954)) (leaf 466194883345)) (.fork (leaf 56679153) (leaf 124808194449539))) (.fork (.fork (leaf 53385567) (leaf 68727060930605)) (.fork (leaf 50064736314) (leaf 139105067032699))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 1059748007188411278803332268172)) (leaf 457201197817)) (.fork (leaf 55958169) (leaf 120407194820635))) (.fork (.fork (leaf 4530727) (leaf 62127843434573)) (.fork (leaf 41743278143) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 4424157) (leaf 475188568873)) (.fork (leaf 57285435) (leaf 132506252353741))) (.fork (.fork (leaf 54335955) (leaf 85218258542619)) (.fork (leaf 54628696190) (leaf 693292364427837485998026178580))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 1005271995260933923337441165334)) (leaf 453979579121)) (.fork (leaf 55450203) (leaf 114908697059469))) (.fork (.fork (leaf 4489713) (leaf 53328528793625)) (.fork (leaf 58384753) (leaf 137997233119323)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 1257824460501553204927940493436)) (leaf 470758843163)) (.fork (leaf 56924943) (leaf 129207851573347))) (.fork (.fork (leaf 53942691) (leaf 72018749857795)) (.fork (leaf 52212482138) (leaf 140204444672183))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 1129071441495734758279226654792)) (leaf 461765157637)) (.fork (leaf 56318661) (leaf 123709622493385))) (.fork (.fork (leaf 5014110) (leaf 67626341195803)) (.fork (leaf 46843117578) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 4440501) (leaf 7147429601283)) (.fork (leaf 57842559) (leaf 134702322065461))) (.fork (.fork (leaf 54696447) (leaf 96217938927759)) (.fork (leaf 441898509007) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 990414902064831194602836918288)) (leaf 452368769771)) (.fork (leaf 55253571) (leaf 103915728511021))) (.fork (.fork (leaf 4489617) (leaf 35738356211743)) (.fork (leaf 58384693) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 1247920940039696207939779362936)) (leaf 467671458581)) (.fork (leaf 56859399) (leaf 125909316690019))) (.fork (.fork (leaf 53598585) (leaf 69823350956087)) (.fork (leaf 51272843340) (leaf 140200551768223))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 1084492905179650891422031331382)) (leaf 460020114175)) (.fork (leaf 56138415) (leaf 123705863954577))) (.fork (.fork (leaf 4555235) (leaf 67624059232283)) (.fork (leaf 43756789853) (leaf 138005018534011)))) (.fork (.fork (.fork (leaf 4432411) (leaf 476799378221)) (.fork (leaf 57629541) (leaf 133605897822307))) (.fork (.fork (leaf 54516201) (leaf 87421577486363)) (.fork (leaf 437603017411) (leaf 762606125262424593148619816980))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 1049828770395719859609753681960)) (leaf 455590388467)) (.fork (leaf 55777923) (leaf 116008879808643))) (.fork (.fork (leaf 4506025) (leaf 53332555767885)) (.fork (leaf 39058595863) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 4407803) (leaf 473577759523)) (.fork (leaf 57105189) (leaf 132505178546321))) (.fork (.fork (leaf 54139323) (leaf 85216110813211)) (.fork (leaf 53689057392) (leaf 140204578791547))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 1158785629363652716749034913876)) (leaf 464584073995)) (.fork (leaf 56498907) (leaf 124806046703747))) (.fork (.fork (leaf 5218380) (leaf 68725718556749)) (.fork (leaf 48185458718) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 4456871) (leaf 33538661785629)) (.fork (leaf 58039191) (leaf 136903762043081))) (.fork (.fork (leaf 54876693) (leaf 98416693764227)) (.fork (leaf 443643552467) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 871577492225609516479488393248)) (leaf 443777786579)) (.fork (leaf 54893079) (leaf 99517413531813))) (.fork (.fork (leaf 4456873) (leaf 34636696870935)) (.fork (leaf 58186665) (leaf 136904298930377)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 1178586625400023222798062420060)) (leaf 464718308107)) (.fork (leaf 56515293) (leaf 124806583574659))) (.fork (.fork (leaf 5218508) (leaf 68725987057693)) (.fork (leaf 48453926946) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 1049843277505555235159850156072)) (leaf 455724622579)) (.fork (leaf 55794309) (leaf 117111747322053))) (.fork (.fork (leaf 4506085) (leaf 53332690001951)) (.fork (leaf 39192829977) (leaf 138003407855771)))) (.fork (.fork (.fork (leaf 4424085) (leaf 473711993635)) (.fork (leaf 57236277) (leaf 132505178579089))) (.fork (.fork (leaf 54155709) (leaf 85216110829595)) (.fork (leaf 53823291506) (leaf 140204578857083)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 990414902064898750246514917392)) (leaf 452503003883)) (.fork (leaf 55401045) (leaf 107212249784323))) (.fork (.fork (leaf 4489627) (leaf 37933755179011)) (.fork (leaf 58384705) (leaf 137997098901563)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 1247920940039705215139034103928)) (leaf 467805692693)) (.fork (leaf 56875785) (leaf 127008827564131))) (.fork (.fork (leaf 53746059) (leaf 69825364418639)) (.fork (leaf 51407077454) (leaf 140202833862815))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1084509830362490931464203714614)) (leaf 460154348287)) (.fork (leaf 56154801) (leaf 123709085524113))) (.fork (.fork (leaf 4563499) (leaf 67624193450011)) (.fork (leaf 44562194537) (leaf 138005018599603)))) (.fork (.fork (.fork (leaf 4440451) (leaf 476933612333)) (.fork (leaf 57645927) (leaf 133605898084451))) (.fork (.fork (leaf 54532587) (leaf 88521357615247)) (.fork (leaf 440421933773) (leaf 792339658304644127970357018656))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 935920755438411884356153589818)) (leaf 450892194535)) (.fork (leaf 55073325) (leaf 102814740275227))) (.fork (.fork (leaf 4473257) (leaf 35737953542169)) (.fork (leaf 58384665) (leaf 136905372803241)))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 1198399711211152762293703704676)) (leaf 466329117457)) (.fork (leaf 56695539) (leaf 125907840344261))) (.fork (.fork (leaf 53401953) (leaf 68727329169461)) (.fork (leaf 50467438656) (leaf 139105067163771))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 1064685864255900868649226977326)) (leaf 457335431929)) (.fork (leaf 55974555) (leaf 120409073868827))) (.fork (.fork (leaf 4538755) (leaf 62129722466349)) (.fork (leaf 42686259806) (leaf 138004616012003)))) (.fork (.fork (.fork (leaf 4424165) (leaf 475322802985)) (.fork (leaf 57449295) (leaf 132506789159081))) (.fork (.fork (leaf 54352341) (leaf 85222151577731)) (.fork (leaf 434381398715) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 1015176725534081272640691126410)) (leaf 454113813233)) (.fork (leaf 55597677) (leaf 114912724066449))) (.fork (.fork (leaf 4489723) (leaf 53330676293657)) (.fork (leaf 58384765) (leaf 137997233135739)))) (.fork (.fork (.fork (leaf 4407727) (leaf 470893077275)) (.fork (leaf 57056031) (leaf 129207986053219))) (.fork (.fork (leaf 53959077) (leaf 72019286728707)) (.fork (leaf 52615184480) (leaf 140204577906811))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 1129071441495734758279360872520)) (leaf 463107498759)) (.fork (leaf 56335047) (leaf 124801751244899))) (.fork (.fork (leaf 5014111) (leaf 68723570810925)) (.fork (leaf 47245819920) (leaf 139104127393965)))) (.fork (.fork (.fork (leaf 4440525) (leaf 11545476112387)) (.fork (leaf 57990033) (leaf 135804115935383))) (.fork (.fork (leaf 54712833) (leaf 97318389293101)) (.fork (leaf 442032743119) (leaf 841863303177095435342177665044)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 911196409186092210184163819568)) (leaf 448073278175)) (.fork (leaf 55040553) (leaf 101716972740661))) (.fork (.fork (leaf 4465183) (leaf 35736342749209)) (.fork (leaf 58219437) (leaf 136904835899561)))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 1188499817268455153417691201632)) (leaf 466060649233)) (.fork (leaf 56548065) (leaf 124807926014083))) (.fork (.fork (leaf 53205321) (leaf 68726792233005)) (.fork (leaf 49796268086) (leaf 139105066770555))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 1049843277800734667185862017064)) (leaf 457066963705)) (.fork (leaf 55827081) (leaf 120406926319643))) (.fork (.fork (leaf 4522489) (leaf 62126769446957)) (.fork (leaf 40132468775) (leaf 138004481400955)))) (.fork (.fork (.fork (leaf 4424117) (leaf 473980461859)) (.fork (leaf 57269049) (leaf 132506252353737))) (.fork (.fork (leaf 54319569) (leaf 85218258313243)) (.fork (leaf 54494462076) (leaf 140204713140347)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 1000319630567095617528907464724)) (leaf 452771472107)) (.fork (leaf 55433817) (leaf 112711552868493))) (.fork (.fork (leaf 4489697) (leaf 53328528777241)) (.fork (leaf 58384737) (leaf 137997233119291)))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 1252872095844639916863203786938)) (leaf 470624609051)) (.fork (leaf 56908557) (leaf 129207851311203))) (.fork (.fork (leaf 53778831) (leaf 69826572574823)) (.fork (leaf 51944013910) (leaf 140203907735727))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 1129071441495703231432567619656)) (leaf 461630923525)) (.fork (leaf 56187573) (leaf 123709622460617))) (.fork (.fork (leaf 4972718) (leaf 67626206978075)) (.fork (leaf 46574649350) (leaf 138005287166179)))) (.fork (.fork (.fork (leaf 4440493) (leaf 478410187567)) (.fork (leaf 57826173) (leaf 133606435217507))) (.fork (.fork (leaf 54680061) (leaf 96211495673899)) (.fork (leaf 440690401997) (leaf 792339658304644129070137147424))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 955748349207967563039883952259)) (leaf 451160662759)) (.fork (leaf 55237185) (leaf 103915459813421))) (.fork (.fork (leaf 4473289) (leaf 35738356146207)) (.fork (leaf 58384685) (leaf 136905641205941)))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 1228113899115955198964373258352)) (leaf 467537224469)) (.fork (leaf 56728311) (leaf 125909316427875))) (.fork (.fork (leaf 53582199) (leaf 69823350956079)) (.fork (leaf 51004375112) (leaf 139105067245805))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 1079557465668652625655670014100)) (leaf 458677773053)) (.fork (leaf 56007327) (leaf 121510599237829))) (.fork (.fork (leaf 4555177) (leaf 67623924949019)) (.fork (leaf 43488321625) (leaf 138005018271867)))) (.fork (.fork (.fork (leaf 4424189) (leaf 476665144109)) (.fork (leaf 57613155) (leaf 132507057823917))) (.fork (.fork (leaf 54499815) (leaf 87421576536091)) (.fork (leaf 437468783299) (leaf 742796666782183246296282071052)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 1044890913106887354177939357734)) (leaf 455456154355)) (.fork (leaf 55630449) (leaf 114912858316945))) (.fork (.fork (leaf 4497955) (leaf 53332555767837)) (.fork (leaf 38118957065) (leaf 138001394393243)))) (.fork (.fork (.fork (leaf 4407779) (leaf 472369652513)) (.fork (leaf 57088803) (leaf 130307497500845))) (.fork (.fork (leaf 54122937) (leaf 85214231765019)) (.fork (leaf 53286355050) (leaf 140204578660475))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 1158785629363652716749034520660)) (leaf 464449839883)) (.fork (leaf 56367819) (leaf 124805778268291))) (.fork (.fork (leaf 5021876) (leaf 68725718556701)) (.fork (leaf 48051224604) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 4440573) (leaf 29140078338053)) (.fork (leaf 58022805) (leaf 136903762026697))) (.fork (.fork (leaf 54860307) (leaf 97318524526761)) (.fork (leaf 443509318355) (leaf 871577492225609515379708264480))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 871577492225609516479488393296)) (leaf 447939044063)) (.fork (leaf 55024167) (leaf 100617059377319))) (.fork (.fork (leaf 4456953) (leaf 35736342732825)) (.fork (leaf 58203051) (leaf 136904835670185)))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 1188499817268455151218130681952)) (leaf 464852542219)) (.fork (leaf 56531679) (leaf 124807791796355))) (.fork (.fork (leaf 52822711) (leaf 68725987057749)) (.fork (leaf 49259331630) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 1049843277800703140339202981928)) (leaf 455858856691)) (.fork (leaf 55810695) (leaf 119311307415701))) (.fork (.fork (leaf 4522421) (leaf 62125695688749)) (.fork (leaf 39729766433) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 4424105) (leaf 473846227747)) (.fork (leaf 57252663) (leaf 132505178579145))) (.fork (.fork (leaf 54303183) (leaf 85218258296859)) (.fork (leaf 54225993848) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 990414902064898750246649135120)) (leaf 452637237995)) (.fork (leaf 55417431) (leaf 107213323526147))) (.fork (.fork (leaf 4489633) (leaf 40133852209157)) (.fork (leaf 58384725) (leaf 137997098901595)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 1247920940039705221737177612408)) (leaf 470490374939)) (.fork (leaf 56892171) (leaf 128108474212521))) (.fork (.fork (leaf 53762445) (leaf 69825498701903)) (.fork (leaf 51809779796) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 1129071441200555326253214793800)) (leaf 461496689413)) (.fork (leaf 56171187) (leaf 123709085556937))) (.fork (.fork (leaf 4972590) (leaf 67626072694811)) (.fork (leaf 44964896879) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 4440469) (leaf 478275953455)) (.fork (leaf 57662313) (leaf 133606032564323))) (.fork (.fork (leaf 54663675) (leaf 89620063739907)) (.fork (leaf 440556167885) (leaf 792339658304644129070137081888))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 940910596906454227163330347068)) (leaf 451026428647)) (.fork (leaf 55220799) (leaf 102815008776219))) (.fork (.fork (leaf 4473269) (leaf 35738221977645)) (.fork (leaf 58384669) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 1228113899115946189564484649072)) (leaf 467402990357)) (.fork (leaf 56711925) (leaf 125908377215173))) (.fork (.fork (leaf 53565813) (leaf 69823350956063)) (.fork (leaf 50601672770) (leaf 139105067229307))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 1064700371882249584611865968782)) (leaf 458543538941)) (.fork (leaf 55990941) (leaf 121509793800269))) (.fork (.fork (leaf 4538825) (leaf 62129856897103)) (.fork (leaf 42951385169) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 4424185) (leaf 475457037097)) (.fork (leaf 57465681) (leaf 132507057627309))) (.fork (.fork (leaf 54483429) (leaf 85222285795459)) (.fork (leaf 435992208065) (leaf 703197093815532109814848192524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 1030033819615609698666218192928)) (leaf 454248047345)) (.fork (leaf 55614063) (leaf 114912858284177))) (.fork (.fork (leaf 4489725) (leaf 53332555702301)) (.fork (leaf 58399683) (leaf 138001260109979)))) (.fork (.fork (.fork (leaf 4407735) (leaf 472235418401)) (.fork (leaf 57072417) (leaf 130304007577645))) (.fork (.fork (leaf 53975463) (leaf 72020360470531)) (.fork (leaf 52883652708) (leaf 140204578398331))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 1138976170883411369896697168012)) (leaf 463241732871)) (.fork (leaf 56351433) (leaf 124802288115811))) (.fork (.fork (leaf 5021748) (leaf 68725718491165)) (.fork (leaf 47380054034) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 4440533) (leaf 13745036271621)) (.fork (leaf 58006419) (leaf 136901614280873))) (.fork (.fork (leaf 54843921) (leaf 97318390276241)) (.fork (leaf 442166977231) (leaf 841863304062557166928214392852)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 911196409186092210184164016176)) (leaf 448207512287)) (.fork (leaf 55056939) (leaf 101717107974313))) (.fork (.fork (leaf 4473219) (leaf 35737416622125)) (.fork (leaf 58383297) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 1193447346517305449837751713954)) (leaf 466194883345)) (.fork (leaf 56679153) (leaf 124808194449539))) (.fork (.fork (leaf 53385567) (leaf 68727060930605)) (.fork (leaf 50064736314) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 1059748007188411278803332268172)) (leaf 457201197817)) (.fork (leaf 55958169) (leaf 120407194820635))) (.fork (.fork (leaf 4530727) (leaf 62127843434573)) (.fork (leaf 41743278143) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 4424157) (leaf 475188568873)) (.fork (leaf 57285435) (leaf 132506252353741))) (.fork (.fork (leaf 54335955) (leaf 85218258542619)) (.fork (leaf 54628696190) (leaf 693292364427837485998026178580)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 1005271995260933923337441165334)) (leaf 453979579121)) (.fork (leaf 55450203) (leaf 114908697059469))) (.fork (.fork (leaf 4489713) (leaf 53328528793625)) (.fork (leaf 58384753) (leaf 137997233119323)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 1257824460501553204927940493436)) (leaf 470758843163)) (.fork (leaf 56924943) (leaf 129207851573347))) (.fork (.fork (leaf 53942691) (leaf 72018749857795)) (.fork (leaf 52212482138) (leaf 140204444672183))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 1129071441495734758279226654792)) (leaf 461765157637)) (.fork (leaf 56318661) (leaf 123709622493385))) (.fork (.fork (leaf 5014110) (leaf 67626341195803)) (.fork (leaf 46843117578) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 4440501) (leaf 7147429601283)) (.fork (leaf 57842559) (leaf 134702322065461))) (.fork (.fork (leaf 54696447) (leaf 96217938927759)) (.fork (leaf 441898509007) (leaf 792339658304644129070137147440))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 990414902064831194602836918288)) (leaf 452368769771)) (.fork (leaf 55253571) (leaf 103915728511021))) (.fork (.fork (leaf 4489617) (leaf 35738356211743)) (.fork (leaf 58384693) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 1247920940039696207939779362936)) (leaf 467671458581)) (.fork (leaf 56859399) (leaf 125909316690019))) (.fork (.fork (leaf 53598585) (leaf 69823350956087)) (.fork (leaf 51272843340) (leaf 140200551768223))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 1084492905179650891422031331382)) (leaf 460020114175)) (.fork (leaf 56138415) (leaf 123705863954577))) (.fork (.fork (leaf 4555235) (leaf 67624059232283)) (.fork (leaf 43756789853) (leaf 138005018534011)))) (.fork (.fork (.fork (leaf 4432411) (leaf 476799378221)) (.fork (leaf 57629541) (leaf 133605897822307))) (.fork (.fork (leaf 54516201) (leaf 87421577486363)) (.fork (leaf 437603017411) (leaf 762606125262424593148619816980)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 1049828770395719859609753681960)) (leaf 455590388467)) (.fork (leaf 55777923) (leaf 116008879808643))) (.fork (.fork (leaf 4506025) (leaf 53332555767885)) (.fork (leaf 39058595863) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 4407803) (leaf 473577759523)) (.fork (leaf 57105189) (leaf 132505178546321))) (.fork (.fork (leaf 54139323) (leaf 85216110813211)) (.fork (leaf 53689057392) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 1158785629363652716749034913876)) (leaf 464584073995)) (.fork (leaf 56498907) (leaf 124806046703747))) (.fork (.fork (leaf 5218380) (leaf 68725718556749)) (.fork (leaf 48185458718) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 4456871) (leaf 33538661785629)) (.fork (leaf 58039191) (leaf 136903762043081))) (.fork (.fork (leaf 54876693) (leaf 98416693764227)) (.fork (leaf 443643552467) (leaf 871577492225609516479219892256))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x4341098113038e0464194811f03ae049c11e812f027e04da23dc0010016000c00780070026004416b82db04f60a4c19c833b002e06d40db81bb037e030c0f480c503da033406981f9033a11740ee8473017a0c0422d81e106f611ec234817d04c605c412b8165049e054c233811b022a043c084810101f203c40748479038207fc10080e703f603bc06a81f301ee033c0de80ff03de0b8c08381eb021a084c0dc8113038e0bec08c8329023e075c093823f025e050409b8139046604fc098823d0252091411281cd0706109403180ad00de02c402980ab08e911e6000800b00120054001800f0026001400882d704ee09e413d8017036a06dc0dd81bf018607a406281ed019a034c0fc80df01ca03b407a80fd020a042c088819d08e602ec05e8301067a0d0418981cb043a087c08f8113042e049c0868211039204bc083820b038e0a24145813701fe0ca409f80f701de039c07081fb01aa07cc06781bd03de0b8c14181eb03ae06e411e82fb02a2107c126806302c601bc231805500b605ec23c818104de07941cc81e704e6062c0c883eb07e20aec14380bf016606a2233c121025204c409c814102920544126816308c605ec233818088f700040058009002a003c003801300220b5c19c833b036a06dc0dd81bf018607a406281ed019a034c0fc80df01ca03b407a80fd020a11740ee8473017a0c0422d81e107b20f741ed8419038e015c108806f0226018c237846d02ca04ac12b813302e204ec131814302fa090422c839303ad119e000800b00120054001800f000e004c002801105ae09dc13c829306720cec0da81b7037606fc06181e9018a07b406680d303f2037c07280ed01ea03f4082845d03ba11cc05d80bd0602116c0f0846902fa098c0b8825702ca093c0a98245029608fc0a1813b046a04cc095822d0246089c08e81cd022e0e0c23281d707460ca41d081c70422119c10a8063010202b4084806f010a02c4080805300aa016c03d80ab01f203c40748475067a0d0418981cb0442045410c82130392041c1058289051603fc07b80ef01ce03840fd81f3037a0a0c23c826f03ca0e640f3827303160fac16082bd057607640e981cf07020e2c190843e88f3006400d8021005a06840c382750322079c1fa82cf034e0714217843106f2067c20b44758002002c009800505ae0b6c13b82790526005c0118025001a06d40db81bb037e030c0f480c503da03340ce847301760704206820106860d140fd8433086a07cc19a81ab035a0df40de81d903a60a7413f829507d60ff401b8041007d11960048015005a0e4c1cb81e503ce09d4137445b88b61194043809d012111de000800b00120054001800f000e004c16b8339067606d40db81bb037e030c0f480c503da033422e81dd05ce0e441ca82df08b206f40be81f303f6038407380ef01ee03fc083810d022611dc0908129026204e40a0814908ea05440a9824d049e058c0b2846304ae05ec0b8826303c20f2c1f0846a88ef000400582db0236087c08a81cb021e0c4c08481c10202080407c80f101d111d60048015029208fc0a881d7049a0f1c1ee816308d605ec2314473817202da238c00700260564125815103b605241a78141039604e410f813102520482233c0010016001c00982d705b606d40db81bb037e030c0f480c503da033406981f901be039407680f501fa041410881130232047c093812f026e04fc0a3814f08de078c134846302c6056c0a9814b028604ec099812b0246119c0e5834f0626076c0e0824d03fe0544073814901de050407b813901fe04c408381290426048408d811488cf0004005800700260b5c16d81b5036e06ec0df80c303d203140f680cd01a607e4233822103b604541a682130382041c0ff80ff01ce03dc077446f8002002c003801300220b5c16d827b002e06d40db81bb037e030c0f4819d06f611b409581330276050c0a58153049e076c1a7834d070a072c0e0842504460bec08b81b9042a07ac08481ef0202033c07c80d501e207ec074820088db0004005801305b60a4c00b819d0246047408b82150212040407c80f101d211b40e0833d0626108c0e58383043e089c0e6446d8002002c00882d704f60a4c00b81b5036e06ec0df80c303d203140f680cd01a607e40ce81ff0402039c0fd80ef01aa03dc06780ff03de041c0f582130372045417d811b084a089c1c181cc88d7002400a802d07220e540f281e704ea09ba234c009002a00b40cd818304e209d40f2839903cd119e000800b00120054003801305ae0ce40da81b7037606fc06181e9018a07b406680d303f2037c07280ed01ea03f4082802d08ba0774125824d02c20544129814902da050412f813904ce04c40948121043e044c10881c707220e540f281e704ea09ba22ec009002a003c1d383a508ba1064043809d0121118e0048015001e001c00983390676118c043809d012211940f0826102de09540ee83a7074a1062232c009002a003c1d783ad0831118e003801306720cec22d845d03c20774130816f04a911860058007002600341a7834d070a1034227805300de01aa22fc0070026056c126815303b6052c1a78143039604ec11081330256048a22ec00b000e004c006835706aa103222dc00b000e004c006837106de103222cc009002a00b40cd818304e209d40f283e503cd) (ReplayFast.packedGroup 5 0x14c037806100c601940348467073a0f14194839b08d211940f1837b071a11841c2842d084a10541ad832308911196000800b000e004c16b82db06720cec0da81b7037606fc06181e9018a07b406680d303f2037c07280ed01ea03f4082810b022211740ee845b03c211dc0ed834f069a072c0e0821d03fe047c073812701de04bc07b813701fe04fc0838147021a053c0898471043e05840908253025205b4098825f02720504233826904ce118c232816303ae056c0a9823e88df00040058009002a003c003801300220b5c16d8339067600340da81b7037606fc06181e9018a07b406680d303f211740ee8473017a0c0422d81e108ee076c1a7834d0396070420681ff00a6021c073806f013a03bc031809101ee03fc083810d0226087c0908129026204e40a0814902a2119c0e3841904260f1c08a846908be05f40b1826308c605c4134825703c605940ae846f02aa04940a6812d028a04f409a44678016002400a800f000e004c006847703b60d3c1a6840d010e027404883dd07b6106223bc0010016002400a800700260b5c19c833b036a06dc0dd81bf018607a406281ed019a034c0fc80df01ca03b407a80fd020a00b40cd818502fe11740ee845b03c209940b9825902ce11dc1288155029a051409e8135025a04942338151049a058c231847d08f611e40f183d907ba0f6c1358269038e098c22c821102e20e4c089825703ae11d40b28121049e04a40a98131047e050409c447d8002002c0048015001e001c009801105ae0ce419d81b5036e06ec0df80c303d203140f680cd01a607e406f80e501da03d407e810508ba077423980bd0602116c0f083c3078e0f140e384190422015c089806f00c611d40908129026204e40a0847d03c60dec237846d02ca04ac12b813302e204ec131814302fa090422c839703ad11f60048015000e004c19c833b005a066c0c2845d03ba116c0f0826b04d2098c22c8171072e095c0eb8165047e093c0a944758002002c16b82db036a06dc0dd81bf018607a406281ed019a034c0fc811b043e04540e582130626041c0e080ff03fe03dc07780e688f311ec234826903c5119e000800b0006003c16b82db036a06dc0dd81bf018607a406281ed019a034c0fc80df01ca03b407a80fd020a042c0888149028204e409881290242046c08a810f0212040407c80f101d2119c0e083130396087410f811f0226049c0868211025e041c0e3813701fe0ca409f80f7047a03bc0eb80e705c603840de81fb03e5119e000800b0006003c16b81b5036e06ec0df80c303d203140f680cd01a607e40ff820101ce07ec07781f301ee06f407f82e3020e)) (q (ReplayFast.packedGroup 3 0xcec00b800d036a06dc0dd81bf018607a406281ed019a034c0fc80df01ca03b407a80fd020a042c088819d08ba077423980bb017a0c0422d81e108ee076c1a7834d03960704206821d03fe014c043811f01ce01bc04e812701de018c048812f01ee04dc07f813f020e051c086814f022611c410f81610242094c094816d0262097c09c8179028205240a8846708d2106423783c7055e0ac41c8839508d607940f3817b04ce09b4139846303c606440b1837b070a117c212821905f2072414483f688d300040058009002a000c0078007002600140088279002e006c006819d034211cc05e830108ee076c1a7834d081a) (ReplayFast.packedGroup 0 0x2002c00480150006003c0038013000a004416b82db0672)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x10000000000000001000002005004044101000090000000040000010042040260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000000001000002005004044101000090000000040000010042040260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x82d90015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x80020 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x55423781dd07920f7c1ba835903ca07840ed839904a2079c0b3827502d6060c0b8817d04c511be0058009002a003c003801300220cec17482ff002e00b40ce819b030a05fc23280bd0602118412b817108de0e640f283cb076e116c0f0826b04ca078c0b9837b07820964216816700ee022c0518251010a027405381db0102026c05083850776109422b844905fa02d40d480bf06560302237c009002a001c009833b005a11bc0f083e106e6079c0ed827504a2060c0b3817d08bd11be005800f000a004414982e905fe005c016819d033606140bf8465017a0c04132826302e605f41358259030611640f18167030e0dec0af82510326055c12481db04860e341c28145027a08dc09a812d04520734236844f0106029404280a700ee027c216830f084911b600082790522009423280bb070206b41be81d903a60b0c16483fa88d7002400a846107260e5c0f2845902fa116a22ec0010016002400a8003001e001c009801104f20a44149833906760ba417f8325004a119405e830108c6054c0ad816308c20574127815503b60534120835906e605140eb81dd03c204f411b82b507260e5c1598255026a079422c816f025a0f941db83bf04c208a40f3817b04d207340c081e3070e09cc1bd8193085a01dc0428083089e06b41be83f903a51186000800b0012000c00780070026004416b82db04f20a4413d829306720cec179831106120c9400b8025036a06dc0df81c10396030c0f480c5018e032c016819d0336119405e830108c6054c0ad816304e205f4230845d02ca05741278155048e076c0a6835906e605140ee81e1027a0954131813502de096c0968261024a05ec134822304de078c08b818706f60e341c28191032611a40958133027608dc0a1824103ae0ad417182e7056606f40e381f1042a07e408481ff0202039c07c80ef01e203dc07480ff0402041c0fd821303e604540668221019208a40f581cd03720bec212809f014e029422781ad06fa0fe40e944698002002c0048003001e001400882d705b609ec14982f306220c2400b81b5036e06fc0e081cb018607a406280c70196067423280bb017a0c042338113043e048c1138221039a045410c81c9051211a415881c70426041c07f80f701de039c0ff81f901a607c406681bd01920a0c0f583f103720be4152842503be02241b6835f013a025c2254469800a004400b819d08ca02f418083f707ea0be41528299084a077c0ec808906da0d9404e80970895119e000800b0006003c16b82db05e60c240da81b7037e070406181e9018a031c06580d103ee07f407280ed01ea03f4082810d0422041c0e380ff05be03dc0de80ef03e2039c0ff81f888c700040058003001e0b5c16d82f306220c2419281b5036e06fc0e081cb018607a406280c70196052c0a1813b026604ac0918221022a118c0e382e705be075c0de823f03e205040fc813903fe04c4073812901de048407b821f01fe044c086810688c700040058003001e0b5c16d82f306220c940da81b7037e07040e580c303d2031406380cb01a207dc0fe80e501da03d407e81050422084c0898107043e03fc09080f7025203bc09880e7027207fc0a081f9047e07c40eb82e303791176000800b00120054001800f000e004c002801105ae0b6c149833906760bcc1888309064a005c0da81b7037e07040e580c303d2031406380cb01a207dc0fe80e501da03d407e8105005a067423280bb017a0c040b4816f08ba07741d483ab07be0dd41ac81e103b6098c130817104b605ec134816b04de078c0b3818704ea0dec128819103ce05541cb839503ae071c12082110286044c09d821f026604ac09182270442073408a82190706084c0e48107051203fc07b80ef01ce07fc0fc81f1037a0a0c1f882f9054a10940ef844d0112027404b445d8002002c00480150006003c0038013000a004416b82db05260cec179831105d20bfc1848017036a06dc0df81c10396030c0f480c5018e032c06881f703fa039407680f501fa0414016819d08ca02f4180845d04ae050c0b8813b02ea098c099817b04d20784095826f03c60ecc1da83e104ea0dec0f38395038e0844089821f044e07341c184530106029404280a700ee027c216830f08491186000800b0012000c00780070026001416b82db06720bcc1888309036a06dc0df81c10396030c0f480c5018e032c06881f703fa039407680f501fa041423280bb055e09fc14581c7037a072410881f1043207e411081ff0246039c09580ef026603dc09d80ff0286041c0a5846102a60554231815d03ba11740b24465817202da22ec009002a001c009833b04ae05c40ba826302f607841f0845c88c7002400a8003001e001c009833b064a00b41ef837506b207840ed8263049e05c40b2816b02d2059c0b7825104c205540bd824104de075c13a839703cd1186000800b0006003c1888309064a072c0a68241028a075c09e82e7026a071c0968213024a088c10d445d80120054001800f064a00b40cd827104de05f413a817703ce05cc1cb845d03ae0554120445f800e004c19c833b02ee098c0b981e104b20dd40ee445d800e004c19d825704b205c40b3826304a207841b981da88b7002400a800700260ce419d83cb079207840ee826302e2095a22cc009002a00b40cd818304e209d40f283e503cd) (ReplayFast.packedGroup 5 0x30c0f4819d08ca02f4180846108ba088408a845907320e540f281c7076e084c08380ff01ee03bc07381ff03f2034c06680c903d606e417d845b077e0dec1c2842d084a01dc042808088b700040058009002a003c003801300220d44179831105d20bfc016819b030a119405e830108c6054c230846b08b20e640f283cb076e076c223824f00ba0594037845b00ca09ac0f1837b078210b222cc0010016002400a8003001e001c009800500220b5c16d829306720cec179831106120c9400b81b5036e06fc0e081cb018607a406280c70196067423280bb017a0c04231815308ce044c10f846108ba088408a821903920a2c144846b03ba11640be817702e609640b3846d03c20ecc1da83cb07c20dcc0f281e703b60e4c1c8824f04a2075c0e3816502aa090410982570286041c0b8813b01fe05d409980f702f609a409580ef0302078c11380e704e60dec0e681ff03220e0c0fc845303e202940de80a70506027c1f882f9084911b6000800b00120054001800f000e004c002801104f20a4419c831105d20bfc1928025004e072c23280bb017a0c04231815302b6058c233846108ba088410c81c9051611ac0ee825502de0984131817b04d205c412d818103c6095c1bd816502ba093c0aa824703b605341c68385028a11b40f283e5076e0eec0f3842d04e601dc04580a30322064c042809d014e11a4041809b014204ac2278457089204cc0d681af065a04ec11b81d302860fe412082b303ad11b6000800b00120054001800f000a0b5c13b827905260c44174831f064a009c0e584650176119c089821f024204a4098845d044208640e4828b07260e440eb8241028604ec11a81330256089c23481cd006600f401a8041005e00dc01c83e908da0a0c22783eb010606bc15e808503a601ec21e44598002002c00480150006003c00282d705b609dc13c82f306220c240da81b7037e07040e580c303d2031406380cb08ca02ec233845d0442045410c81c905160a240c18459030e0e440c58191038e084c08380ff01ee03bc07381ff03f207c40de828307d60fc415d8287017e02cc0d4446b8002002c00480150006003c0038013000a0b5c16d827704f20cec1798311061206d40db81bf0382072c06181e9018a031c06584650176118c0a9846708c21174110811504320724145828907920f7c1ba835903ca07840ed83990722093c0f381c702ca084c0b4810702de03fc13080f702f603bc0c080e704e607fc0c5819103f207c40de828307d60fc415d8287017e02cc0d4445d80120054001800f000e004c19c833b064a00b42308123025604cc09d814308ba059423581d70482)) (q (ReplayFast.packedGroup 3 0x2400a8003001e001c009800500220b5c16d827704f20ce419d82f306220bac17f83090042009c0da81b7037e07040e580c303d2031406380cb01a207dc0fe80e501da03d407e8465017602f4231815302b6058c233846108ba088408a821903920a2c144846b03ba09540b7845907320e540f281c707960edc10981e1020e082c13080ff01ee081407780e703fe07e40f881bd0506116c1dd83bf08da078c1348183030e062c0c883eb07e20fd40d78287034e0b3c22b81c3038a01b4183830300de016c217446d8002002c00480150006003c00882d705b609ec179831105d20bfc1848017036a06dc0df81c10396) (ReplayFast.packedGroup 0 0x10016)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x10000000000000001000002005008044101000090000000040000010042040260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000000001000002005008044101000090000000040000010042040260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x82d90015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x80020 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xa2c1fa447b800a00b40cd818508f202ec05e837b060a078c135826302e2095c0b2815d02aa09040a1813b026604ac09182210432072414282cb05160fd223cc0b9016d11c600b819d085a109403b808501011196149802d033606141c2835303c60734135822704c604ac0b8813304ae04ec0b2814302ba055412044758002002c001800f000a004416b827b05260b7417080170036008c01281b5036e06f406181e9033a068423b80e501da03d407e810502fa098c0b8825702ca05740aa8241028604ec099812b0246088408a810f0212040407c80f101d2080406d81f5019e118c17482ff0612116c0e381c9042608441428107022603fc10f80f70242089c0778129039a039c098835303fe04e406c8141047207cc11f80cd02a6091c064815b03d6058c0dc825505f605bc130826903c60dec1c6842508de020404481ad06fe0e04042809d03aa076403b808f01260a841ff842d083606ac186841088c700040058003001e004416b82d904f60a4c16e8017001a06d40db81bd018607a4062819d037610340f681ef00a603340f5806f03e606e403180d905f607fc07380ef01ee03fc083810d0226087c0908227025207340988353027210940a0837b047e078c0a9826902b609840b1816f04a911a6000800b0006003c003801300220b5c16c82db04f60b7417082e50672005c00681b5036e06f406181e9033a11dc07280ed01ea03f4082810b0222060c0be826302e211a40e5821d08c6047c0ee812704ae04bc0b2813702ba11d409f815503b611941a68143038204ec099812b0246088408a810f08ce04240eb8101047a03e40a880f102b203a40b0820104a6036c0b681f504be033c23881e306f60e141c68479038e0c240dd840d03de014c0f5806f0372018c17d842488f300040058003001e004416b82d904f60b7400b81b5036e06f406181e9018a067423b80e501da03d407e810504260844083811301fe087c07b812101de04a4073813103fe04e406c814103e608fc0668153019207b40ad81eb0376058c0dc82e905fe095417d816f084a0984040817b010a09bc03b81e5076e10b2234c0010016002400a8003001e001c00982d705b20b6c16e82e105ca0ce40da81b7037a030c0f480c5069e0d5c188831303b607740dd81c104ae07b40b280cd049e07cc0a980d903fe039c07780f701fe041c08681130232047c093812f026e04fc23481c70426045408d8121025204c409c8141029208fc0a881d7049a0f1c0b181e504aa09bc0b7817b04c111d600480150006003c17082e508ee039407680f501fa0414127847502a6071c1088113043e04840948131027205040a4823f02a2075c12683c702c6079412a826f02de05ec13044778002002c001800f05ae0b6416d82dd036a06dc0de80c303d2031406380cb03e2035c06f81fd01b207040f982f3019a07b40dd44758002002c001800f05ae0b6416e81b5036e06f406181e9018a0c2423481bb027e07b409b80cd025e07cc09380d9023e037c10e80e5022203b408580f5020a03f2239c46d02a208f2238c009002a000c00782e104ce09a4137826103ca05bc1e28255038e058c108815b0226054c10f823f024205040948139026111be00b819d070a0e34212844f013e029c052446d80220a4c00b819d049e09340a98163047e09540a0816f04b604e413081df026209a41b5812903c608941bd8389039a10941b180890896027404b446b80120054001800f05c200b40cd846b0426071c1e2846903ca061c138819102fa0fc413181c902e21182235c009002a000c00782e5005a066c08a811b024204a40988139028205240a8824d02c609540b7826102f611ac0eb83c703ca09c4137817d030e098c0c8817107e211840e4446b848208fc0a181530276093c09981650256095c0918171023a098c10d817d0392060c1f88191030d11a600480150006003c17283c5065207940eb826f047a05ec0a88261049a05bc12a816288cf00040058003001e0b5c16c82dd05c206d40db81bd018607a40628325065206ec0e381ed0426033408381f301fe036407b81ff01de039a232c009002a000c00782e5029609040a981d702b60f1c0b181e504aa09bc0b7817b04c1118e000800b00120054001800f000e004c16b82db05ba0b84172833b036a06dc0de80c303d2031406380cb03e2035c1e483a7074a0dd41aa835903ca075c0e381e10382076c13781fd02f6039413080ed02de03d40b480fd02ca0414127821102a6044c11f821f0282048409c813102511186000800b0006003c003801305ae0b6416d82dd067206d40db81bd018607a4062834f06ae0c4418981db03ba06ec0e0825703da0594066824f03e6054c06c81ff01ce03bc07b80ff020e043423082190282046c09c8121026204a2230c003001e0b84172814b047e050c0eb813b065204cc0e3812b0426048c08e821a88bf000c00782e105ca052c11f814303ae04ec1948133038e04ac10881230442086222ec0150006003c00882e1002e006c0ce81a101ee081c07f81c3020e083417e8213038a10840e3830700c60e7c037805500b610c42178379082d116e001800f05c20b941848325038e075c10882410432050c110813b024604cc095445980120054001800f000e004c1728339029a090c0aa81d702ba0e9c0b2825703b9) (q (ReplayFast.packedGroup 6 0x2f4180834d08ea0704025820100a2036c02681f5019e118c17582ff0612116c0e381c90422084c14282890226041c10583f507e2087c07f81a7051e0a3417c8465040a07140e1830706061094217806300de016a238c0010016002400a8003001e001c009801105ae0b6c13d829305ba0b8401281b5036e06f406181e9005a066c0c2847701ca03b407a80fd020a061c13a81890322065423881e7043e0f6c09081c7025208440988139028208fc0a9815b02c6095422e81db069a11940e0846b0392086410d82210426048c11481070256073407f813301ee04ec11b80ef028608ec073824103fe055412480d902ba07cc0b280cd04ae03240b881eb04c606e413582fb03c611bc0d6837f07020df40ea81d903a60a5c15082c3080111ae0008003000a004413c8293002e006c012802d033a06840cd818508f202ec142828907ea0fc4146828105f20a9405983e7035206b4060835d08de078c135826302e2096c12b81df02ca05740aa8241028604ec099812b044e07341a48363086e112c046809d012d11be0088479017a0c041bd846e88bb00040018005002209e4149801700360094016819d0342066c0c2847701ca03b407a80fd08f202ec05e830104a2093c0aa81650482095c0a181710276098c099826b0256078c091822706f608840e6811504320e0c10981c904160a1414483f507e20a3c14082f9038a0f9c21283d7035a027c22880a701491186000800b00120054001800f000e004c002801105ae0b6416d82dd05c2005c0da81b7037a030c0f480c5005a067423c80bb017a0c041a783110626076c0dd81c104a207b40aa80cd048207cc0a180d9027607fc09980e7025603bc09180f7023a03fc08b8107021a044c08c811f024e04bc09b813f047a0544126816304aa05bc130817b030211840c1818704ea06440f383db038e106410a821300ae0424106821b00de04040e48063040e0a1414483f507e20a3c14682f9038a070c1838303083d118600480150006003c008829305c211e405d80bd060205f4134826303c605c412b846102ca072412782850512054c11f8141027204c40948121044a046c0e681150706043c1098109041a071c08083db0736081c0f3827303220fd4147828d050207140e1830308b91166000800b00120054001800f000e004c002801105ae0b6416d827904f60a4c16e82e1002e006c01281b5036e06f406181e9005a06740d0847701ca03b407a80fd020a11e405d80bd06020f74192832903ce06ec0e382750422060c089817d04c605c412b845902ca051409e8135025a049423581cb068a0d3c189846103b607040e4824f08ce0a141448153022a052c08d8143024204ec0948133026204ac09c8123044e050408e81cd0292045c0a88215049a04240b1810104aa03e40b7825b01e20984074817b04d208040c081e301b609cc1bd838303ea06240c880cf07ea0fc40f7828105f20a940f583e7084a077c0dc81ad015a0d7c21c80b1015511ae00280110526005c0ce847701ca03b407a80fd020a11e405d80bd0602087c1118121022e04a410a8131021204e4080814101f20524078815101d211ac0ed824d049e058c0a982550296117c0b7825b02860724130813b050a0a240bd8269026606040f1812b04e60dec1138191039a0fd41f88383051a0be415280b3084a077c0d48089018202741b58363012e112a235c0010016000c00780070026004416b82db04f60a4c16e8017001a06d40db81bd018607a40ce8479017a0c041a7834d03821034233820100a6045406d806f044207d403181230452033c09581cd03de04cc1a981eb027606e40a182fb029610940a9837b02b6078c0b1826904aa09840b7447b8002002c00480150006003c003801300220b6c17082e5005a066c23b80e501da03d407e810508f202f41808469030e09d40c8819508e2046408f8127025e04dc09f847b03ae0f1c1ee832903ca079c0e3827108fa08440be81c904c608640b8811b04ae1164230812102ca05140e58129027a04c409a8139025a0504092845f0446054c10d824f08ce076c1a681c088f700040058009002a000c007800700260b5c16c82db05ba0b840da81b7037a030c0f480c5005a066c1218145027a04d4096812508f6072c1a783110626076c0dd81c104a207b40aa80cd048207cc0a180d9027607fc09980e7025603bc09180f7023a03fc083846b04e207941f283c503ce071c23e821304360722235c005002211e405d80bd060205f4131817104ae11840b281c9050a0a24145846b05f20a941438473016603040d4447b805a066c111847b043e07940908271025205f423a813104c6076c09c81710282095c11f8165049e054a238c009002a000c00782e108ee039407680f501fa04140858113042e08440e481c708fa0f6c0f344758002002c003801300220b6c23c80bd06020d3c1a68475038111ee000800b00120054001800f000e004c00882d705b20b6c13d82dd05c206d40db81bd018607a4062847701ca03b407a80fd020a11e405e830107ca0f141db81e7038e0844089821f08f611f40e4821b0432084c1108107024603fc09580f7026603bc09d80e7028609040aa825103b60d341df8465038207fc06c81f3019a03240f681eb037606e417482ff05f611c223ec00508f202ec14282cb0512) (ReplayFast.packedGroup 4 0x11dc07280ed01ea03f40828479017609940b9847b03ba0ea41d583c907be0e9c1d2835706b2075c0e381cb03b60844089821f024204a40988139028208fc0a9824f02ca05a40b7826102f60604234819108b205f4131817102d6059c12881550482050c09d81330256048c110821903920a14144828b08fa0be41f8445980120054016819b030609c413a81e50732079a23ec0050022005c016819d08f202ec05e8301050a0a24145847d07e2079c1528275030605f4134826303c6096c1bd81df0712109422c8089013a025a234c009002a004423c80bd0602061c13984690732079a22cc44d03bd11ee00480150006003c002801105c20b9423b80e501da03d407e81050216044423c80bb017a0c0412c816702be055c23d8399057211640eb8243028a04f409a812d024a11840e5821d0446047c093812f026e04fc11e815108e2060c0be826302e2095c0b2815d02aa09040a1813b026604ac0918221022a043c084810101f203c4074847503b60934127816302a6095411f816f0282098409c817b026206040948121043e044c10b82110392071c142828907b6079c139819107ea0fc414682f9054a02cc23680c1035111d6000800b0006003c0038013000a004416d82dd05c2005c01081bd033a11dc07280ed01ea03f408284790176))) (q (ReplayFast.packedGroup 2 0x5f41088177022605cc10f82590242059c09482510262055409c82410282050c11f813b02a604cc127812b02ca089c12b81cd02e205d413481e306f60e0c229806b010602940378085014e014c03b809f081a1094174830f085911ee00480150006003c0038013000a004417082e5067200b40cd818502fe) (q (ReplayFast.packedGroup 1 0xcec00b800d033a11dc07280ed01ea03f40828479017a0c0423d81e107660ed41e583e1075e0eb41b8836f06e60dd41d8845903ae071c0e581db03ba) (ReplayFast.packedGroup 0 0x16002400a8003001e001c009800500220a4c17082e50672))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x10000000000000001000002005000044101000090000000040000010082000260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000000001000002005000044101000090000000040000010082000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x9d40c1845d017602f4180845902aa117c0b8846103c2077412b816508ca071c17382af05620e4416f81d7037a09040f9814301b204ec06f813301ca04ac07680f501fa0414085811108c60cf41a6831308ce076c0e58113042e093c10e810d0392054c08f8107051208fc09380ff028204bc07b8205027204dc0778131027e039c094823d01c208940a8824501b6073412681f502c6033c12a81ef02de07ac13081b902f609a417d818103c609cc1bd83830322108c1fa83f701120a640d18287013a07640e1808f06620bdc20944638002002c0038013000a004416d82930676005c0f3802d033a09d40c1845d017602f4180846103c207040ff80e701de03dc07f8107021a044c08c8463023e0d3c09381db025e093c09b8153027e08fc11e814102a2091409c824d0262058c0948255024208940b7811b039a098410c817b04d207240c0826f03c60a2413981e506f60e0c0c883c107ea0fdc14c82f903b210941c0809f089e029c05244658002002c00480150006003c003801300220b5c16c82db04f20a4413d829306760bbc1938017004a06d40db81bb03ce030c0f480c503da033406980d701ba038c07580f301f6040c016819d04ea060c22e80bd060211840f0820f022211940eb82b507260b8c15981bd03e6036406f80e501da03d407e81050422044c23381c103fe039c07780f701fe041c1098115023604840948131027205040a4815108d20d3c0ed824f049a054c0b1814b04aa050c0b7813b046a0984099817b04d204ac0c0826f03c6048c113827303ca0dec08e81cd03260f0408b8383042a042408080f901e203a410080db03ea033c0f781eb03720bec212809f014e029422781ad06fa0fe40e9446980160054001800f000e004c008829306760bbc1858327001a079c01682750306117405e830108b205540a68145027a04d4096846103c2072c206845b0442014c0438153045201bc04e815b049e0734033806900d601b404c816303b6115412a835307760efc1db816f0892115c1308349069609a422081e307020dec22744678002002c001800f000e004c008827905260cec1778017003600340f3802d033a068413a818308ba02f4180846103c20cf41a0834d0626076c0e5824f043e054c090814b0252050c098813b027204cc0a0812b0292089c0a881cd049a058c12a816f04c205ec134826f03c607941bd8383076e0f042118081013e0214053807300ee0294216844f06fa1052232c0010016002400a8003001e001c009800500220b5c16c827704f20a4c19d82ef06160c9c00b8027036a06dc0dd81e7018607a406281ed019a00b40ce82750306117405d80bd060211640aa845f08c207841208143027604cc0958465067a0d3418981db0396093c10e8153023e08fc0938141025e04e409b8131027e04a411e8121044a054410f81cd049a044c10b81630422072412a810505120a2c0b7825b01fa098407a817b04d203b40c081e301ca09cc1bd838301be062c0c8842301b2018c04081f300de02140de805f00fa0a0c22a83eb07e20f0c1db83c1035e0a9422b83bd03bd1196000800b0006003c0038013000a004416b82d905b609ec149833b05de005c0da81b70376079c06181e9018a07b406680d301ae00b40ce82750306117405d80bd0602117c23081e1038207f407280ed01ea03f408282110226046408f8127025e04dc09f823d02a2118c1a18345069e076c127824d02a6058c11f8255028205bc12d813904c204c40bd8269025206040f18121044a09cc1bd811b039a064408a82190706084c0e4810705120a2c07f80f701de039c0ff80d901aa07cc06781bd03de0a0c0f583f103720be4152842503be02b41af80b1015610ca231c00b00120054001800f000e004c008829306760bbc1858327004e00340f3802d04ea060c22e80bd060211840f081cb081a116c10f8053010e054c113806f013a056c12781cd00ce01a4035806d0132058c0ed845504aa0d4c1e183b707760efc0b78457089209840d78349069609a422081e306f60e0422744618002002c001800f000e004c16b82d905b60ce417781b5036e06ec06181e9018a07b406680d301ae117c0b8837106de0dcc1ba81cb0382076c0ee81fd04ae03940b280ed049e03d40a980fd08b6041222fc0010016002400a8003001e001c00982d705b20b6c149833b05de0c2c193800d036a06dc0dd81e7018607a406281ed019a034c06b802d04ea060c0be845d017a11640aa817504c605ec13481e104de078c1d983b507960dc41b781e506f6072c0e0840d07260e440fe805303ae071c072806f048203b4035814301ea114c09d80fd070604cc08281cd02560844113821f0225116600380130676079c0168275030605f422c816704a2117c0ed817106e6098c0f0445f800e004c19c845902ce0574128816503b6095c1ac81dc88bb02e405b445b8002002c001800f05ae0b64177830b064e06d40db81bb018607a406281ed019a052c0a1813b026604ac0918221022a116c08380ff01ee03bc07381ff01b207cc0de82df05c6071c0eb8211047e044c0a0821f02720484098812888b7000c007830b064e04341098113038e087c173812103ae04a411f8131028204e222cc00700260ce419d81e7005a09d40c1817d02ee05cc0b5825902e20774131837503c1) (q (ReplayFast.packedGroup 3 0x35c016819d04ea060c22e80bb017a0c0422c8155029a051409e8135025a049423081e108be0f241ab835506b2072c0e0840d03b6088c0fe8053022e039403780ed00c603d407e810508b6054c127816502d205bc130817b04d2060413781e304e607941bd819107260e4415c81d7038e090410a821102860424089813b0202087c09980f9025603c4091822701d208840e6820104320e0c06d81c9084a0a2417d82f903720fc40f5828303de06f40fa80ce88bf00040058009002a000c00780070026001400882d705b209ec149833906760bbc1858327002e00740da81b70376079c06181e9018a07b4066802d033a) (ReplayFast.packedGroup 1 0x800b00120054001800f000e004c002801105ae0b6416d827b05260cec177830b064e005c00681b5036e06ec0f380c303d203140f680cd01a6)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x14000000000000001000002009000044141000090000000040000010002000260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000000000001000002009000044141000090000000040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6c423181e307060e240e68225044e04a410f81310226085c09c8211039205040828289051608fc07e815301ea093c076816501ca095c06f817104ba036413181df03e605f415281bd03060a0c0c3819107e1118e000800b00120054001800f000e004c00282d705b20a4c19c833b072e0e54177830b064e06d40db81bb038e075c06181e9018a07b406680d301ae037407180eb01e603ec081820f0222117405d845f069a0d541b7831303b607740f081cb043a047c093812f026e04fc11e8151049a058c12a816f04c209a422c818302e2096c0c382570322065c0b2824f02a608fc0a08139026204a40908225043e073410b83690392077c144828b054a0b5420383f705520b3405f80b30351117e000800b00120054001800f000e004c00882d705b20b6c149833906760e641cb839505de0c2c193800d036a06dc0dd81c703ae030c0f480c503da033406980d708ba02f40e081fd01ca03b407a80fd020a08440898119023e049c0978137027e08f40a8845f06b20dcc1a781dd03c2072c206821f00a6021c090806f013a04a4031806900da0264098845502720edc1dd83bf0282115c11f815302b6058c12a816f04c2118c1c2835303c6073422c822702e204ac12b813302ca04ec0ae814302aa0902231c009002a000c007800500220e5c193801703ae067422e80bb017a0c042248463035202cc05a82fd084a0dec18281e304d211640c18171030e095c0c8816502ba05541208143027604cc0958123044208640e4828b050e0b341fb4463817e0cac060445f8002002c00480150006003c0038013000a004416b82d904f60a4c19d8399072e0e54177830b064e005c00681b5036e06ec0e381d7018607a406281ed019a00b40ce819b08ba02ec05e830103b609340b1845f03c2118c0b8816b02ce09440aa8241028604ec099812b024611841e4835703ca072c2068271043e08840298121044e045410c806f0252073410981c900c604c4083820b05120a2c09c80ff028203dc11f80ef02a6039c12781ff02ca03640b480d503e605bc06781bd04c207bc141826903d611a40f181b907060bec21244618002002c00480150006003c0038013000a004416b82d904f60a4c19c8397072a0bbc1858327036a06dc0dd81c703ae030c0f480c503da033422e80bb03ba118412a825706860d140b7825b02ca09841278153048a08fc0a08139026208bc094822b0242089408d81cd022a086410981c9020e082c144828b01fe03dc07780e703fe036406a81f3019e06f40f7828303d606e417d846908ce0e0c1b481e303be09a4152818307e206440c344678022005c0ce845d017a0c042338425015602c4056446988ba02f41bd830703c6071413482cf03060fd40c8818688cf000413b82790526005c0118025033a10d421981ad066a06ac18c831b03b2073c0e882d305360ffc1f5803f008200da231c0010016002400a8003001e001c009800500220b5c16c827704f209ec149833907320e5c1ca82ef06160c9c00b8027036a06dc0dd81c703ae030c0f480c503da0334016819d0336116c0b9845d017602f4180817508b2098c0f1817d06f6060c138818703ca062c0c88195032e0f241db83c103ba09640b3825102aa09040a1813b026604ac091811d022e0854084810101f203c4074820101b611841a18345068e118c12e825702ca093c0a9823f028204e409881290242089408d81cd022a08641c182130392041c144828b01fe03dc07780e703fe036406a81f3019e06f40f7828303d60fac1f881b9035e0be41438425016602040d48085018201e418c83b9062a10ea231c0010016002400a8003001e004416b82d904f60a4c1cb839505de0c2c1938017004600940da81b70376071c0eb80c303d203140f680cd033a117405e830108c6119c0e482190436046c1098121044e041c09481cd01fe04c411880f7027203bc0a0823901ce08fc0ff824701b203540f980cf037a07bc0f581b905f6109404f80ad014e02c405280ab08a6113c21981ad071e0e040d5831b03aa07640e882d1052a0ffa233c0010016002400a8003001e001400882d705b209ec149839505de0c2c00b8023036a06dc0dd81c7018607a406281ed019a067422e80bb017a0c04144828b08ca06f40f981f501b2033c0ff81ef01ce07ac07781b901ee0bec07f8425020e02b410980b1022a02ac08d8121044e04a411681cd046210cc18d81ab06320d7c0e881cf03be0aac15482a5080911960008009002a0014008827704f20e6400b8027033a117405e830105060fac1f881af05f20a9421281df01020ef4042807d08ad118e00282930052117405d81b107120e0c0ef81cd05aa089c08d821903920a2414582a507ee101c16682a9016602fc0d444618016000c007800700260d44177800d081a111c05480b1015d117e0058009002a000c007800700260a4c19c839705de0c9c00681d708b605cc22e80bd07660ed41b88375039610340ee821f00a60964090806f02ce04a403582510262055409c82410282050c11f813b02a604cc127812b02ca089c12b81cd02e205d422c81e307060dec229445d817202da22dc009002a001c009833b073200b40cd818502fe05dc132817d03c209c41e581e488b3002400a800700260cec1cc802d03360614134826b04e2098c0f283cb03c1) (ReplayFast.packedGroup 5 0xc0422f833d067e0d341aa836f0626076c0ee81e10396087408f8127025e04dc09f823d02a209340b1825502de0984231845902e2096c12b8165049e054c11f8141027204c40948121043e044c10b8211039204141048289051603f407a820301da039406f80d901aa07cc06781bd03de0a0c0f584690372108c17d8063010202240378085013a016402f8075012e11541db845b03c609a40c181870316064423283f107ea0f341528287034e109c0ef844b03860c5c214445b8002002c00480150006003c0038013000a004416b82d904f20a4c19c833b072e0e54177830b064e005c00d800d036a06dc0dd81c703ae030c0f480c503da033406980d701ba038c07580f301f6040c1078111033a068422e80bb017a0c0422f833d06820d341aa836f0626076c0ee81e10396087408f8127025e04dc09f823d02a209340b1825502de0984231845b039a11640b8825702ca093c0a9823f028204e409881290242087c089821704220724082820905120a2c07e80f501da039406f80d903e606f414184690846018c040809f00de0214053805f00e601dc0528455076e0f04216844f06fa105222cc0010016002400a8003001e001c009801105ae0b6413c829306720cec1cc8397072a0bbc1858327002e006c00681b5036e06ec0e381d7018607a406281ed019a034c06b80dd01c603ac07980fb0206083c088802d033a06840cd845d017a0c0422f833d06820d341aa836f0626076c0ee81e10396087408f8127025e04dc09f823d02a209340b1825502de0984231845b039a116413181e302fa0dec138842303ca020404f83b707820214053807300ee0294216844f06fa105222dc0010016002400a8003001e001c009800500220b5c16c833906760e641cb839505de0c2c19381b5036e06ec0e381d7018607a406281ed019a034c06b80dd01c603ac07980fb0206083c088802d0336116c0b9845d017602f422f834d06aa0dbc18981db03ba07840e58259043a059c08f8251024e05540978241026e050c09f813b047a04cc0a8812b049a058c12a816f04c2118c11282270252087c0988113042e04e410881c902820414144828b047e03f40a980f5049e03b40b280e504ae037c0b8825d01b2116413181f303c605f40de837b030609c40c381e5031606441db83c108c9118e000800b00120054001800f000e004c00282d705b20a4c19c833b072e0e54177830b064e00a40da81b70376071c0eb80c303d203140f680cd01a6035c06e80e301d603cc07d8103041e044422d817308ba02ec22f834d06aa0dbc18981db03ba07840e58259043a059c12881550482050c09d81330256)) (q (ReplayFast.packedGroup 1 0xcec1cb839505de0c2c1938017004206d40db81bb038e075c06181e9018a07b406680d301ae037407180eb01e603ec081820f0222067422e80bb017a) (ReplayFast.packedGroup 0 0x10016002400a8003001e001c009800500220b5c16c827b0672)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x14000000000000001000002009000044181000090000000040000010002000260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14000000000000001000002009000044181000090000000040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0x2c001800f000e004c16b82d905b60bbc1858327036a06dc0dc81bb018607a40f581ef019e043c084810101f203c4074846703820d340ed824f02a611a40e382e705be075c0de823f03ea050406d813901c204c4073812901de048407b821f01fe044c086810688d300040058003001e0b5c16c82ef064e06d40db81b90376030c0f481eb03de033c06a80d901be039407680f501fa041410882130226041c10f80ff024203dc09480ef0262039c09c80e10282036c11f81f503ae0b8c0de44678002002c001800f05ae0b64177830b036a06dc0dc81bb018607a40f581ef019e035406c81ff0402039c06d80ef03ea03dc0de80ff05be041c10981c688c300040058009002a000c0078013000a004416b82d905b609dc13c829305de0c2c19383e5002e06d40db81b90376030c0f481eb03de033c06a80d901be039407680f501fa0414016819d0336061423180bb017a0c04232815502fa09ac0c1827103c6061c0f2837b03160e4c1c882b903ae071c12082110286044c09d821f02660484095822d0252048c11381310442073409c811504320e0c0a08213039208fc083824701fe03dc07780e701c207fc06d81c103ea0cf40de8423050602241f5809d012a1182232c00b00120054001800f000e004c008833906760d4417783e107be005c00f800d03ba0784016819d033606140bf826502e609640b38463017a0c040ae825102ca076c12b834f069a05c4206826300a601c4135806f010a078c031806b00fe0e141bd838d084a108c22982fd034a0f5c20e4463817202da230c027058206bc15d81d9039e0f441c083330889117e00480150006003c003801306720cec19383e507c20f7c0ee81e1005a066c0c2817f04ca05cc12c816702be055c08e8123025604cc09d81430296054c22f815502ba09440b281db04ae0d3c0b881cb04c6088c0be812504e204b40f28135072604f40eb82430289117e00480150006003c003801306720cec19383e507c20f7c0ee81e1005a066c0a68241028a075c09e8393026a07940968271024a05f41118263039605c41a7825703b60594127445d8002002c00480150006003c003801306720cec19383e507c20f7c0ee81e1005a066c0c2817f04ca05cc12c8167069a0c4c0ed81cb04a208840aa8123025604cc09d8143029609040a981d7049e0e4c0b281e504ae09c40b8817d04c5116e001800f06160c9c0a4823d0282075c09c82e70262071c09482130242046c08a44598006003c1858327043611641098123038e04ac173813303ae04ec120814288b3000400582db0432086c110810f039604241898101038203e410080f101d1) (q (ReplayFast.packedGroup 4 0x7a40f581ef019e035406c802d033a066c22f8463017602f4180846502aa11840e5834f0626076c0e081ff01ce03bc07b80ff020e04340898119023e049c0978137027e116c0a8824d02c609540b7826102f6119c0e382af05620e4416f81e5037a09c413781f502fa09a40c380db04c6078c0c8845902e2096c1bd81c904ae0a241fb816507ea0be414382a5049e0a6405981df048a07640d48389018210941b583670112112c04e809688cf00040058009002a000c00780070026001416b82d905b609dc13c833906760bbc19383e507c20f7c0da81b7037206ec0ee81e1018607a40f581ef019e035406c802d0336117c08b8463017611840e5834f0626076c0e081ff01ce03bc07b80ff020e08541098109022a086c080811b039203e40908289051603c409480e90262080409c80db028207d40de82e30506075c11f8153049e059412b817104c605f40c18271030e07940c5819107d60fc415d8287017e02cc0d444618002002c00480150006003c003801305ae0b6416d833906760bbc185832707c20f7c0da81b7037206ec0ee81e1018607a40f581ef019e117c08b846502aa1184131817104ae0594233811508ba08840e08123025604cc09d81430482075c17182e7037a071c0fa821501b60424100810101d203e407844678002) (ReplayFast.packedGroup 1 0x40058009002a000c00780070026001400882d705b20b6c19c833b05de0c2c1f283e107be005c0da81b7037206ec0ee81e10186)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x18000000000000001000002009001044101000090000000040000010002010260 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x18000000000000001000002009001044101000090000000040000010002010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x4f5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x2020220 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x10340fe805301ca01bc076806301ea03f408282110226087c0908227025207340988353027210940a0837b047e078c0a9826902b609840b1816f04a91196000800b00120054001800f000e004c002801105ae0b6416d82ef06160c9c1f281b5036e06ec06181e9018a07b406680d301ae037407180eb01e603ec081802d0336116c05d80bd0602117c0e5845d022a060c138818703ca062c0c68191032e06641c983910572075c0e3820f0222087408f812708ca087c0908129026204e40a0823f02a6118c0ed834d038207f423080e5020a03b407e80f488c7002400a800700260ce419d83e107be07740f0802d033606140bf826502e609640b38251049e05540b2824104ae050c09d81330256118a232c0010016000c007800505ae0b6413b827905de06d40db81bb018607a406281ed019a116c05d8113042e08440e48105051203f407a80ed01ca037c06c81f3037a0a0c1f583f105760a1c05f80b30351118e0058009002a000c00780070026004419d835105de0bec1f083df002e00340f0802d033a066c0c2817f04ca116c05e830108be05c412e826304d6078c1bd8463083e109419e8385081a111c05480b1015d118e000800b0006003c0098005002209dc17782fb002e0074011802b001a067422d80bb04fa117c0e580630112027c037809d014e014c02c808f014a103419e833f08b202fc0d480b3016a0f3c17b842b07aa06cc0ef82c705460fb420282f50356103c20983150346073c1f9822d0392048410f821688b3001400882930046116c22f81cb058a11640d480c1062a118c0d5831906c20c740e681df044a089c094821f0462085c0e881c905560a942024463801e004417d8017033a103c178841088b3002400a800500220bec1f280290056116c05d80bd016602d41e782f708560f541f181b307a6077c1518405080e0a9c0d881d108a608bc1bb838b046a102c15f81d288bf00040058009002a000c00780070026004416b82d905b609e4148829306720cec177832705f60f941f083df002e00940da81b7037607740f080c303d203140f680cd01a6035c016819d033606140bf826502e609640b3845b017602f41808343068a0d3c18981db038209440fe815501ca03b407a80fd020a117c08d8121025204c409c814102920544126816304aa05bc130817b08b2060c138818703ca064c1c981d7048208fc0a18153048e04ec11a824f02660594095822d04ae089c0b881cd04c609ac0f1837b0706109405680b1015610d42198381035a0df418c81d903a6073c14f82c907f5116600480150006003c003801300220a4c19c833b064e0bec1f283e107be005c011802503ba07840ce845b017a0c040be826904c6078c0b8837b04ae0594127845902a6052c11f814303ae04ec15a82b7072604cc0f2812b04de089c0c381cd032a0e0c21280ad016202ac21a8433070206b40d5840303b1117e000800b0006003c16b82d905de0c2c19381b5036e06ec06181e9018a07b40668115021e0424080846108be075c17182e7037a071c0f9821301b2041c0ff80ff01ce03dc07744618002002c00480150006003c00282d705b209dc13c82ef06160f940da81b70376030c0f480c503da0334016819b08b602ec0c18271030e07940c5819107220ae40e382110426086408381c901fe0a2407b80ef01ce07fc06c81f3037a0a0c1f883eb050e0aec05980bf0351117e000800b00120054001800f000e004c002801105ae0b6413b827905260ce419d82ef06160bec1f083df002e008c01281b5036e06ec0ee81e1018607a406281ed019a067422d80bb017a0c040be826302e2095c0b2824f02a608fc0a08139026204a422f810701fe03dc07780e703fe03640f981bd05be09fc0e382110226086408c81c9023e08941418127045607340978137046604fc11e8151048a09340b1825502de098413481e306f60e0c21280ad016202ac21a8433070206b41be81ab063207640e981cf053e0ff41f5803f008200da22fc0010016002400a8003001e001c009800500220b5c16c829306720cec177830b05f60f941f083df002e00740da81b7037607740f080c303d203140f680cd033a116c05d80bd0602043410981130432071c08c81c9055e0ac41c882df023e089414481e5037a049c0e681f3025e036409b81ff027e039c11e80ef02a2081c126816304aa05bc12d826102f609a413781e3030e0dec1c18191084a0fdc1fa8089050e0a940d1809d0386077c04782f706be104a22dc0b9016d117600480150006003c003801306720cec19383e507c20f7c0ee81e1005a066c0e58221024604ac099813b02861174131817104ae05940ae8155029a09040a281d7027a0e4c09a81e5025a09c422d445d8016002400a8003001e001c009801106720cec177832705f60f941f083df002e00340ee81e1005a06740cd818502fe09940b9825902ce05f4135827103c607941bd839303ae09040aa825103b60d341c2840d084a014c037806288b7072c110800b00120054001800f000e004c008829306720cec17782fb07c20f7c00b800d03ba07840ce8123045204ac0e681330276050c0a5815302b6093c0b181db04aa0d341a9816f081a0984029826900de078c031837b084911660038013048a091c127814b03b6050c1a7813b039604cc110812b0245) (ReplayFast.packedGroup 5 0x67422d80bd0602117c0e584670222087408f8127025e04dc09f823d047e05440a0824d0272076c098834d025210341128053039a01bc1a980630849119e000800b0006003c16b82d905de0c2c0da81b70376030c0f480c503da033406980d701ba038c07580f301f6040c085820f020a071c07e82df01ea06f407681f301ca037c06c44618016000c00780070026004417782fb002e00340ce845b017a0c0422f846103b60d341c2840d084a014c037806288c300040058009002a000c00780070026001400882d705b20b6c13c829306720cec177830b05f60f941f083df002e06d40db81bb03ba078406181e9018a07b4066819d08b602ec05e827d0602117c0e5846502fa098c0b8825702ca11640f2824f02a608fc0a08139026204a4090821f0226043408380ff01ee03bc0738461038e0ac416f82ad037a07cc06c80df03fe03940e080ed067a03d420f80fd013e0414053810b014a044410b821d0392047c1128289024e07340978383026e04fc11e8151048a09340b1825502de09840bd826f030e063c0c883ef07ea0ddc14c844f07020762230c00100160024001800f000e004c002801105ae0b6416d829306720cec17782fb002e00840da81b70376030c0f480c503da033406980d701ba038c07580f301f6040c0ce845b017602f4180845f0396116410782110222085c082821d039203f4112828901ea080c0e680ed0706039421280df03fa018c06c81c100de07cc19e833f00b206f416f82e305061024018803500660fd41f881a7050e070c17b842888b300040058009002a000c00780070026001400882d705b20a4c19c833b05de0c2c19382fb07c20f7c00b8021001a06d40db81bb03ba078406181e9018a07b406680d301ae037407180eb01e603ec081819d08b602ec05e830108be072c232817d04c605c412b816502ba05541c983910572075c0e38241041e050c088813b043a04cc08f812b024e04bc09b813f047a054423181db049a093c0b18153048a095411f816f04b605041308139046609a409881e3025208ac1bd8121044a087c0e68113042e0e0c10881c9084a041414480630112027c07e806f013a029c07a820300a601640478095014a03b420680e5067a0cfc06f80d903e606f4141845907ea0fc40d3828703860bdc2144459800209dc13c803d008a010402380370076010c1f58459057a0b040e781d303b20c6419b83d1065e110a231c0010016002400a8003001e001c009801105ae0b6416d829306720cec17782fb07c20f7c00b800d036a06dc0dd81dd03c2030c0f480c503da033406980d7033a116c05e830108be072c232834d0382)) (q (ReplayFast.packedGroup 4 0x54c0a58143027604cc095823d08c6054412681da88b300040058009002a000c00780070026001416b82d906720cec19383e507c20f7c0ee81e108b602ec232845903ca11a40b1825502de09840bd826904de078c0c3819108d6075c23082af04fe10241f4804f00a20122235c0010016002400a8003001e001c009800500220b5c16c82db05260ce419d82ef06160bec1f083df002e00840da81b7037607740f080c303d203140f680cd033a116c05d80bd0602117c0e5845d022a11940be826302e2095c0b282e305ce06f40e381f30426036408380df01fe039407b80ed01de03d410280e701fa07fc08281c104220cf419f834d0226086420f81db043e07240318089049e0484144828b00de02740a9812900b202540a58131028604e409d8141026605240958245044e073423583f507e2069c14381c305ee10a2235c01d0532068c0ec83d107020cc422144698002002c001800f000e004c00882d705b20b6c177830b064e06d40db81bb018607a406281ed019a116c05e830108be072c22e811502b6054c23481d705c60b9c0de81c703e6084c06c810701be03fc07280f701da03bc07a80e701fa07fc08281c104220d3408981db043e09340908151025205240988141027111a60058003001e001c009801105260bbc17d8017001a) (q (ReplayFast.packedGroup 3 0x93409c81db02620d3409481c1024207fc10f80e7022603bc08680f7020e03fa22ec0010016002400a8003001e001c009801105ae0b6416d833906760bbc19383e107be06d40db81bb03ba078406181e9018a07b4066845b017a0c0422f81cb08ba0454232845906f6078c134826102de09540b18213020e03fc07b80ef01ce118c0eb82e3037a07cc06c80df03fe03940e080ed069a03d40ed80fd049a04140a882110292044c0a0821f02720484098812888c7002400a800700260ce419d83e107be07740f0845b017a117c0e5846508ce044410e811f024e04bc09b813f08b20dec0f1826904c205bc12a816302b6) (ReplayFast.packedGroup 2 0x800b00120054001800f000e004c16b82d905b60ce419d82ef06160c9c1f083df036a06dc0dd81dd03c2030c0f480c503da033422d80bd08be072c23284670222087408f8127025e04dc09f845906f6078c134826102de09540b1815b02a611740e382e705be075c0de823d047e07cc0a8814101b2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x18000000000000001000002009002044141000090000000040000010042010260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x18000000000000001000002009002044141000090000000040000010042010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x4f5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x2020220 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x483d90029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x8000000000000000000000000000000080000000000000000000000000000000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x182ed001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x8000000000000000000000000000000080000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  by_cases h_79 : (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1)
  ·
    have b79 : plus l z d 79 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 14 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_79)
    by_cases h_15 : (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1)
    ·
      have b15 : plus l z d 15 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 14 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_15)
      exact peel_all [31,159] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b15,b79]) rfl
    ·
      have b15 : plus l z d 15 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 14 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
      by_cases h_127 : (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1)
      ·
        have b127 : plus l z d 127 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 127 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 62 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_127)
        by_cases h_63 : (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1)
        ·
          have b63 : plus l z d 63 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 62 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_63)
          exact peel_all [127,255] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b63,b127]) rfl
        ·
          have b63 : plus l z d 63 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 62 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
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
              exact peel_all [5,9,17,25] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,6,9,16,25,30,40,66,100,103,120,126,128,134,138,145,156,159,169,192,255,256] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b20,b33,b50,b51,b60,b63,b64,b67,b69,b72,b78,b79,b84,b96,b127,b128]) rfl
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
              exact peel_all [5,9,17,25] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,6,9,16,25,40,66,100,103,120,128,134,138,144,156,159,169,192,255,256] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b20,b33,b50,b51,b60,b64,b67,b69,b72,b78,b79,b84,b96,b127,b128]) rfl
      ·
        have b127 : plus l z d 127 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 127 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 62 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_127) (eq.mp a))
        by_cases h_63 : (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1)
        ·
          have b63 : plus l z d 63 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 62 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_63)
          exact peel_all [5,6,9,25,40,66,100,103,120,127,128,134,138,156,159,169,192,254,256] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b50,b51,b60,b63,b64,b67,b69,b78,b79,b84,b96,b127,b128]) rfl
        ·
          have b63 : plus l z d 63 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 62 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
          exact peel_all [5,6,9,25,40,66,100,103,120,126,128,134,138,156,159,169,192,254,256] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b50,b51,b60,b63,b64,b67,b69,b78,b79,b84,b96,b127,b128]) rfl
  ·
    have b79 : plus l z d 79 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 14 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_79) (eq.mp a))
    by_cases h_15 : (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1)
    ·
      have b15 : plus l z d 15 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 14 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_15)
      exact peel_all [5,6,9,25,31,40,66,100,103,120,128,134,138,156,158,169,192,256] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b33,b50,b51,b60,b64,b67,b69,b78,b79,b84,b96,b128]) rfl
    ·
      have b15 : plus l z d 15 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 14 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
      by_cases h_73 : (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1)
      ·
        have b73 : plus l z d 73 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 8 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_73)
        by_cases h_9 : (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1)
        ·
          have b9 : plus l z d 9 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 8 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_9)
          exact peel_all [5,19] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b9]) rfl
        ·
          have b9 : plus l z d 9 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 8 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_9) (eq.mp a))
          exact peel_all [5,6,9,18,25,30,40,66,100,103,120,128,134,138,147,156,158,169,192,256] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b9,b12,b15,b20,b33,b50,b51,b60,b64,b67,b69,b73,b78,b79,b84,b96,b128]) rfl
      ·
        have b73 : plus l z d 73 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 8 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_73) (eq.mp a))
        by_cases h_9 : (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1)
        ·
          have b9 : plus l z d 9 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 8 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_9)
          exact peel_all [5,19] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b9]) rfl
        ·
          have b9 : plus l z d 9 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 8 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_9) (eq.mp a))
          exact peel_all [5,6,9,18,25,30,40,66,100,103,120,128,134,138,146,156,158,169,192,256] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b9,b12,b15,b20,b33,b50,b51,b60,b64,b67,b69,b73,b78,b79,b84,b96,b128]) rfl
