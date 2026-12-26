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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 39729766433) (leaf 138003676356763)) (.fork (leaf 466329117457) (.fork (leaf 4407807) (leaf 85214231748627)))) (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))) (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))))) :=
  ⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (leaf 52615184480) (.fork (leaf 55597677) (leaf 4522399)))) (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 462973264647))) (.fork (leaf 140200551768223) (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54516201) (.fork (leaf 72018749857795) (leaf 138005018271867))) (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 51004375112)))) (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 1000319630567095617528907464724) (leaf 41206341687))) (.fork (leaf 434381398715) (.fork (leaf 53328528777241) (leaf 105014166282395))))) :=
  ⟨⟨⟨(monoC true 10 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 2 4 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522455) (.fork (leaf 87421576536091) (leaf 56318661))) (.fork (leaf 4391265) (.fork (leaf 787387293610796814962434359326) (leaf 113811198713999)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 54225993848))) (.fork (leaf 55794309) (.fork (leaf 53332555800657) (leaf 43219853397))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440421933773) (leaf 4489677)) (.fork (leaf 472101184289) (.fork (leaf 40133852209157) (leaf 68725987057693)))) (.fork (.fork (leaf 38118957065) (.fork (leaf 4473219) (leaf 34636831121435))) (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))))) :=
  ⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 95119231787051) (.fork (leaf 123709085524113) (leaf 137997098901563)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 53332555800661))) (.fork (leaf 139105066770555) (.fork (leaf 124807926014083) (leaf 85222285795459))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 53328528793625) (leaf 911196409186092210184163819568))) (.fork (leaf 467537224469) (.fork (leaf 53332287332377) (leaf 85218258280467)))) (.fork (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 69823350956079))) (.fork (leaf 54139323) (.fork (leaf 44535523155985) (leaf 140204444672183))))) :=
  ⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 19 38 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 8 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522401) (.fork (leaf 89618989211651) (leaf 4506029))) (.fork (leaf 96211495673899) (.fork (leaf 4538837) (leaf 69827243663423)))) (.fork (.fork (leaf 455724622579) (.fork (leaf 42817151055) (leaf 88520954880137))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470893077275) (leaf 99509627953203)) (.fork (leaf 107213323526147) (.fork (leaf 102815008776219) (leaf 4563499)))) (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 51809779796))) (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 42145980485))))) :=
  ⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 11 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 435992208065) (.fork (leaf 53330676293657) (leaf 57285435))) (.fork (leaf 4407727) (.fork (leaf 56367819) (leaf 124801751244899)))) (.fork (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 96214717030447))))) :=
  ⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15976165094388424707) (.fork (leaf 43756789853) (leaf 139104664330421))) (.fork (leaf 4571523) (.fork (leaf 4538779) (leaf 48453926946)))) (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (leaf 137996964618299) (.fork (leaf 4424185) (leaf 139105067229307))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95111044505613) (.fork (leaf 49796268086) (leaf 4538769))) (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 138003407790235)))) (.fork (.fork (leaf 112706183635021) (.fork (leaf 4407791) (leaf 85216110829595))) (.fork (leaf 15940131898786537499) (.fork (leaf 44964896879) (leaf 4489613))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 14 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4424097) (leaf 4424109))) (.fork (leaf 4440533) (.fork (leaf 55614063) (leaf 53565813)))) (.fork (.fork (leaf 4424177) (.fork (leaf 88521357598865) (leaf 57465681))) (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(monoC true 5 2 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 54663675)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454))) (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 866625127531762202371785605150))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 623) (.fork (leaf 53205321) (leaf 53330676293661))) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 16516610251866202171) (leaf 461496689413)))) (.fork (.fork (leaf 42686259806) (.fork (leaf 444985893593) (leaf 4489679))) (.fork (leaf 44535388905489) (.fork (leaf 58203051) (leaf 457201197817))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),⟨(monoC true 30 10 (by decide)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522423) (.fork (leaf 647) (leaf 4587981))) (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 68725718556701)))) (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 99515801968661))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48051224604) (leaf 137997233119323)) (.fork (leaf 58384725) (.fork (leaf 140204578660475) (leaf 95115071037453)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 61029808365639) (leaf 50601672770))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 4972718))))) :=
  ⟨⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))) (.fork (leaf 131403384741935) (.fork (leaf 35737416622125) (leaf 4407767)))) (.fork (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 15940171481205268579))) (.fork (leaf 56187573) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩,⟨(monoC true 19 8 (by decide)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 693292364427837485998026178580))) (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 123709890896077)))) (.fork (.fork (leaf 57613155) (.fork (leaf 132503030833297) (leaf 53332555767837))) (.fork (leaf 99509359501333) (.fork (leaf 4374813) (leaf 16228415060087103611))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120406926319643) (.fork (leaf 464449839883) (leaf 129207986053219))) (.fork (leaf 448207512287) (.fork (leaf 123709085556881) (leaf 137997098901619)))) (.fork (.fork (leaf 4588027) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4506031) (leaf 69826572574823))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 11 22 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516663028424859803) (leaf 105015642808479)) (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 58399683)))) (.fork (.fork (leaf 85214097530891) (.fork (leaf 458543538941) (leaf 136901614297269))) (.fork (leaf 655) (.fork (leaf 112711552868493) (leaf 53959077))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473577759523) (.fork (leaf 583) (leaf 101716972740661))) (.fork (leaf 56908557) (.fork (leaf 48856629288) (leaf 133605897822307)))) (.fork (.fork (leaf 123709085196433) (.fork (leaf 55073325) (leaf 4497955))) (.fork (leaf 140204713140347) (.fork (leaf 4506001) (leaf 593))))) :=
  ⟨⟨⟨(incC true 28 56 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 8 (by decide)),⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),⟨(monoC true 13 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 1223161534459014884902752075886) (leaf 48934106505241))) (.fork (leaf 4432411) (.fork (leaf 16079778123998781467) (leaf 458812007165)))) (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 665) (leaf 35738356211759))) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 4391263))) (.fork (leaf 35737953558581) (.fork (leaf 437603017411) (leaf 68727329169461)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 1129071441495703231432567619656))) (.fork (leaf 69826572574767) (.fork (leaf 16516663028425121947) (leaf 132507057627309))))) :=
  ⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56531679) (leaf 792339658304644129070137081888)) (.fork (leaf 4424161) (.fork (leaf 54532587) (leaf 72019286728707)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))) (.fork (leaf 4522421) (.fork (leaf 615) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912724033613) (.fork (leaf 122606352326811) (leaf 1064700371365736244199323451438))) (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))) (.fork (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759))) (.fork (leaf 58186665) (.fork (leaf 54494462076) (leaf 457066963705))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 9 (by decide)),⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 645) (leaf 53778831))) (.fork (leaf 4506061) (.fork (leaf 57645927) (leaf 68725718556749)))) (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4497955))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 54876693))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928))) (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 55253571)))) (.fork (.fork (leaf 134702322458677) (.fork (leaf 139103322218701) (leaf 52822711))) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 16408510665058967587))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (leaf 69823350956063) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 58006419) (.fork (leaf 4555181) (leaf 4440573))) (.fork (leaf 4587989) (.fork (leaf 69827243532351) (leaf 1005271996146377638875499642902))))) :=
  ⟨⟨⟨(monoC true 19 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 35737953542169))) (.fork (leaf 140202833862815) (.fork (leaf 114912455172233) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 4530727) (.fork (leaf 123705863954577) (leaf 136904298930377))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 120407194820635))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 4588001))) (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 58384685)))) (.fork (.fork (leaf 4522491) (.fork (leaf 51944013910) (leaf 454248047345))) (.fork (leaf 629) (.fork (leaf 53330676293649) (leaf 16228362279233740827))))) :=
  ⟨⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 461765157637) (leaf 124802288115811))) (.fork (leaf 4358463) (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 85214231765019))) (.fork (leaf 15971660945005240323) (.fork (leaf 136905372803301) (leaf 55958169))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 653) (leaf 67624193450011)) (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 99513654485013)))) (.fork (.fork (leaf 4596271) (.fork (leaf 52231030431771) (leaf 4571547))) (.fork (leaf 56892171) (.fork (leaf 129207851311203) (leaf 55056939))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1054795642494563965795006758954))) (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (leaf 123709890928845) (.fork (leaf 911196409186092209084383756336) (leaf 53332287332425))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258313243) (.fork (leaf 15935627749403353115) (leaf 56138415))) (.fork (leaf 671) (.fork (leaf 69823350956087) (leaf 54122937)))) (.fork (.fork (leaf 53331750412365) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (leaf 4473301) (.fork (leaf 455590388467) (leaf 5218380))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53582199) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))) (.fork (leaf 470758843163) (.fork (leaf 67626341195803) (leaf 136903762026697)))) (.fork (.fork (leaf 89620063739907) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435))) (.fork (leaf 139104127393965) (.fork (leaf 87421577486363) (leaf 792339655980340863884071403552))))) :=
  ⟨⟨⟨(monoC true 5 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 26 52 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522465) (leaf 54680061)) (.fork (leaf 58384669) (.fork (leaf 4407803) (leaf 4268551)))) (.fork (.fork (leaf 4506085) (.fork (leaf 4522389) (leaf 55433817))) (.fork (leaf 24740957888517) (.fork (leaf 35736342700049) (leaf 57269049))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(endC h 13 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140))) (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 4506063)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 476799378221) (leaf 4522391))) (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 440690401997))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 20 7 (by decide)),⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),⟨(incC true 30 61 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 68725718491165) (leaf 38655893521))) (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 4489627)))) (.fork (.fork (leaf 48185458718) (.fork (leaf 127008828055651) (leaf 55024167))) (.fork (leaf 137997233119291) (.fork (leaf 1247920940039705221737177612408) (leaf 4571563))))) :=
  ⟨⟨⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 69825498701855)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 18143888220177) (leaf 88521357615255))) (.fork (leaf 467805692693) (.fork (leaf 4456919) (leaf 62129722466349))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 460288582399)) (.fork (leaf 138001260044443) (.fork (leaf 96217938927759) (leaf 62128917192783)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4522493))) (.fork (leaf 55777923) (.fork (leaf 53746059) (leaf 4424141))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 5 (by decide)),⟨(monoC true 6 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 68725987057741) (leaf 99513654485043))) (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 16223910910703919227)))) (.fork (.fork (leaf 56711925) (.fork (leaf 46732801155093) (leaf 47245819920))) (.fork (leaf 4358465) (.fork (leaf 133606032564323) (leaf 132505178579089))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 58384695) (leaf 1158778375661147563935220793428))) (.fork (leaf 42414448713) (.fork (leaf 53401953) (leaf 62129856897103)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 56498907) (leaf 140200551833775))) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 1188499817268455153417690808416))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),⟨(endC h 26 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 114912858316945) (leaf 478410187567))) (.fork (leaf 131403384971311) (.fork (leaf 140204578693311) (leaf 85216110813211)))) (.fork (.fork (leaf 16084264681195659291) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 35738221977645))))) :=
  ⟨⟨⟨(monoC true 10 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 442032743119) (.fork (leaf 1030033819615609698666218192928) (leaf 57826173))) (.fork (leaf 39192829977) (.fork (leaf 466194883345) (leaf 4424081)))) (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (leaf 58384765) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))))) :=
  ⟨⟨⟨(incC true 7 14 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 13 26 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 61 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 62129856700463))) (.fork (leaf 16512158879041937563) (.fork (leaf 463107498759) (leaf 792339658304644129070137147424)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4505999) (leaf 72020360470531))) (.fork (leaf 138004481400955) (.fork (leaf 51272843340) (leaf 4440549))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),⟨(incC true 21 42 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 41743278143))) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 1178595087880760525202285363292) (leaf 53328528777233)))) (.fork (.fork (leaf 57252663) (.fork (leaf 1064700371882249584611865968686) (leaf 119311039013061))) (.fork (leaf 16512123694669062235) (.fork (leaf 56335047) (leaf 5014111))))) :=
  ⟨⟨⟨(monoC true 15 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 125906229502117))) (.fork (leaf 476665144109) (.fork (leaf 4260121) (leaf 54628696190)))) (.fork (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (leaf 440556167885) (.fork (leaf 4538829) (leaf 139104933028021))))) :=
  ⟨⟨⟨(monoC true 9 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472235418401) (leaf 51132995575837)) (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987)))) (.fork (.fork (leaf 140203907735759) (.fork (leaf 4407707) (leaf 54893079))) (.fork (leaf 132506252353681) (.fork (leaf 137997233119339) (leaf 140204578791547))))) :=
  ⟨⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 128108474425541))) (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903)))) (.fork (.fork (leaf 4972590) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581))) (.fork (leaf 48933972287513) (.fork (leaf 16404006515675783203) (leaf 460154348287))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 679) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462))) (.fork (leaf 4465183) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)))) (.fork (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 4555249) (leaf 13745036271621))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342045) (.fork (leaf 16476112489837125755) (leaf 102814740275227))) (.fork (leaf 56695539) (.fork (leaf 29139004497941) (leaf 54712833)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 4555259))) (.fork (leaf 48930482233367) (.fork (leaf 4440541) (leaf 53385567))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 22 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332555735117) (.fork (leaf 1025081454921766890906921844766) (leaf 136904298930391))) (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 1188499817268455151218130681952)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 478275953455) (leaf 48934106603545))) (.fork (leaf 140204578824415) (.fork (leaf 85214097530899) (leaf 132506789388489))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 43891023967) (leaf 441898509007))) (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 140203773255855)))) (.fork (.fork (leaf 466060649233) (.fork (leaf 133605898084451) (leaf 451026428647))) (.fork (leaf 137996964552763) (.fork (leaf 4473337) (leaf 58384753))))) :=
  ⟨⟨⟨(monoC true 18 6 (by decide)),⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨(monoC true 28 8 (by decide)),⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 23 47 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 65427989127267))) (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 911196409186092210183895384112) (leaf 57072417))) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 85216110796819) (leaf 56154801))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 62127843434573))) (.fork (leaf 140204444672215) (.fork (leaf 57990033) (leaf 4489645)))) (.fork (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4522453) (leaf 53286355050))) (.fork (leaf 55630449) (.fork (leaf 5218508) (leaf 140202833862863))))) :=
  ⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 16 7 (by decide)),⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)) (.fork (leaf 107212249784323) (.fork (leaf 4243741) (leaf 46574649350)))) (.fork (.fork (leaf 4538849) (.fork (leaf 447939044063) (leaf 123709085556937))) (.fork (leaf 454113813233) (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),⟨(incC true 11 22 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 15 31 6 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130306155323469) (.fork (leaf 62126769446957) (leaf 53332287299657))) (.fork (leaf 461630923525) (.fork (leaf 985462537371051437238592258062) (leaf 445120127705)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 577))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 20 41 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 17 35 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99509359386645) (.fork (leaf 4563499) (leaf 4522395))) (.fork (leaf 56875785) (.fork (leaf 46734412161093) (leaf 133606435217507)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 58384737) (leaf 138005018534011))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 35736342732825))) (.fork (leaf 88521357615247) (.fork (leaf 53332287234073) (leaf 62125695688749)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4366867) (leaf 443777786579))) (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4555261))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 57629541))) (.fork (leaf 53332555702301) (.fork (leaf 4506057) (leaf 464584073995)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (leaf 54843921) (.fork (leaf 132506252353737) (leaf 137997098901595))))) :=
  ⟨⟨⟨(monoC true 6 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 12 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384705) (.fork (leaf 130304812884013) (leaf 1158785629363652716749034913876))) (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 437468783299)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 62129856897071))) (.fork (leaf 16408563441617887363) (.fork (leaf 132507057823917) (leaf 56515293))))) :=
  ⟨⟨⟨(endC h 31 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 7129))) (.fork (leaf 53332287348761) (.fork (leaf 1262776220732490710621275799678) (leaf 85218258296859)))) (.fork (.fork (leaf 16079760531812474907) (.fork (leaf 458677773053) (leaf 871577492225609516479219892256))) (.fork (leaf 657) (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(limitC h true)⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),⟨(incC true 18 37 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53975463) (.fork (leaf 473711993635) (leaf 585))) (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 47832447000599)))) (.fork (.fork (leaf 49259331630) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 4555257) (leaf 58384767))))) :=
  ⟨⟨⟨(monoC true 7 5 (by decide)),⟨(incC true 28 56 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 138003676356763)) (.fork (leaf 466329117457) (.fork (leaf 4407807) (leaf 85214231748627)))) (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))) (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))))) (.fork (.fork (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (leaf 52615184480) (.fork (leaf 55597677) (leaf 4522399)))) (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 462973264647))) (.fork (leaf 140200551768223) (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)))))) (.fork (.fork (.fork (.fork (leaf 54516201) (.fork (leaf 72018749857795) (leaf 138005018271867))) (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 51004375112)))) (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 1000319630567095617528907464724) (leaf 41206341687))) (.fork (leaf 434381398715) (.fork (leaf 53328528777241) (leaf 105014166282395))))) (.fork (.fork (.fork (leaf 4522455) (.fork (leaf 87421576536091) (leaf 56318661))) (.fork (leaf 4391265) (.fork (leaf 787387293610796814962434359326) (leaf 113811198713999)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 54225993848))) (.fork (leaf 55794309) (.fork (leaf 53332555800657) (leaf 43219853397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4489677)) (.fork (leaf 472101184289) (.fork (leaf 40133852209157) (leaf 68725987057693)))) (.fork (.fork (leaf 38118957065) (.fork (leaf 4473219) (leaf 34636831121435))) (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 95119231787051) (.fork (leaf 123709085524113) (leaf 137997098901563)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 53332555800661))) (.fork (leaf 139105066770555) (.fork (leaf 124807926014083) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 53328528793625) (leaf 911196409186092210184163819568))) (.fork (leaf 467537224469) (.fork (leaf 53332287332377) (leaf 85218258280467)))) (.fork (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 69823350956079))) (.fork (leaf 54139323) (.fork (leaf 44535523155985) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 4522401) (.fork (leaf 89618989211651) (leaf 4506029))) (.fork (leaf 96211495673899) (.fork (leaf 4538837) (leaf 69827243663423)))) (.fork (.fork (leaf 455724622579) (.fork (leaf 42817151055) (leaf 88520954880137))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470893077275) (leaf 99509627953203)) (.fork (leaf 107213323526147) (.fork (leaf 102815008776219) (leaf 4563499)))) (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 51809779796))) (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 42145980485))))) (.fork (.fork (.fork (leaf 435992208065) (.fork (leaf 53330676293657) (leaf 57285435))) (.fork (leaf 4407727) (.fork (leaf 56367819) (leaf 124801751244899)))) (.fork (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 96214717030447)))))) (.fork (.fork (.fork (.fork (leaf 15976165094388424707) (.fork (leaf 43756789853) (leaf 139104664330421))) (.fork (leaf 4571523) (.fork (leaf 4538779) (leaf 48453926946)))) (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (leaf 137996964618299) (.fork (leaf 4424185) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 95111044505613) (.fork (leaf 49796268086) (leaf 4538769))) (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 138003407790235)))) (.fork (.fork (leaf 112706183635021) (.fork (leaf 4407791) (leaf 85216110829595))) (.fork (leaf 15940131898786537499) (.fork (leaf 44964896879) (leaf 4489613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4424097) (leaf 4424109))) (.fork (leaf 4440533) (.fork (leaf 55614063) (leaf 53565813)))) (.fork (.fork (leaf 4424177) (.fork (leaf 88521357598865) (leaf 57465681))) (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524))))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 54663675)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454))) (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 866625127531762202371785605150)))))) (.fork (.fork (.fork (.fork (leaf 623) (.fork (leaf 53205321) (leaf 53330676293661))) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 16516610251866202171) (leaf 461496689413)))) (.fork (.fork (leaf 42686259806) (.fork (leaf 444985893593) (leaf 4489679))) (.fork (leaf 44535388905489) (.fork (leaf 58203051) (leaf 457201197817))))) (.fork (.fork (.fork (leaf 4522423) (.fork (leaf 647) (leaf 4587981))) (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 68725718556701)))) (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 99515801968661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48051224604) (leaf 137997233119323)) (.fork (leaf 58384725) (.fork (leaf 140204578660475) (leaf 95115071037453)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 61029808365639) (leaf 50601672770))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 4972718))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))) (.fork (leaf 131403384741935) (.fork (leaf 35737416622125) (leaf 4407767)))) (.fork (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 15940171481205268579))) (.fork (leaf 56187573) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 693292364427837485998026178580))) (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 123709890896077)))) (.fork (.fork (leaf 57613155) (.fork (leaf 132503030833297) (leaf 53332555767837))) (.fork (leaf 99509359501333) (.fork (leaf 4374813) (leaf 16228415060087103611))))) (.fork (.fork (.fork (leaf 120406926319643) (.fork (leaf 464449839883) (leaf 129207986053219))) (.fork (leaf 448207512287) (.fork (leaf 123709085556881) (leaf 137997098901619)))) (.fork (.fork (leaf 4588027) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4506031) (leaf 69826572574823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16516663028424859803) (leaf 105015642808479)) (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 58399683)))) (.fork (.fork (leaf 85214097530891) (.fork (leaf 458543538941) (leaf 136901614297269))) (.fork (leaf 655) (.fork (leaf 112711552868493) (leaf 53959077))))) (.fork (.fork (.fork (leaf 473577759523) (.fork (leaf 583) (leaf 101716972740661))) (.fork (leaf 56908557) (.fork (leaf 48856629288) (leaf 133605897822307)))) (.fork (.fork (leaf 123709085196433) (.fork (leaf 55073325) (leaf 4497955))) (.fork (leaf 140204713140347) (.fork (leaf 4506001) (leaf 593)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 1223161534459014884902752075886) (leaf 48934106505241))) (.fork (leaf 4432411) (.fork (leaf 16079778123998781467) (leaf 458812007165)))) (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 665) (leaf 35738356211759))) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))))) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 4391263))) (.fork (leaf 35737953558581) (.fork (leaf 437603017411) (leaf 68727329169461)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 1129071441495703231432567619656))) (.fork (leaf 69826572574767) (.fork (leaf 16516663028425121947) (leaf 132507057627309)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56531679) (leaf 792339658304644129070137081888)) (.fork (leaf 4424161) (.fork (leaf 54532587) (leaf 72019286728707)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))) (.fork (leaf 4522421) (.fork (leaf 615) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 114912724033613) (.fork (leaf 122606352326811) (leaf 1064700371365736244199323451438))) (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))) (.fork (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759))) (.fork (leaf 58186665) (.fork (leaf 54494462076) (leaf 457066963705)))))) (.fork (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 645) (leaf 53778831))) (.fork (leaf 4506061) (.fork (leaf 57645927) (leaf 68725718556749)))) (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4497955))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 54876693))))) (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928))) (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 55253571)))) (.fork (.fork (leaf 134702322458677) (.fork (leaf 139103322218701) (leaf 52822711))) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 16408510665058967587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (leaf 69823350956063) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 58006419) (.fork (leaf 4555181) (leaf 4440573))) (.fork (leaf 4587989) (.fork (leaf 69827243532351) (leaf 1005271996146377638875499642902))))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 35737953542169))) (.fork (leaf 140202833862815) (.fork (leaf 114912455172233) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 4530727) (.fork (leaf 123705863954577) (leaf 136904298930377))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))))) (.fork (.fork (.fork (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 4588001))) (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 58384685)))) (.fork (.fork (leaf 4522491) (.fork (leaf 51944013910) (leaf 454248047345))) (.fork (leaf 629) (.fork (leaf 53330676293649) (leaf 16228362279233740827))))) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 461765157637) (leaf 124802288115811))) (.fork (leaf 4358463) (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 85214231765019))) (.fork (leaf 15971660945005240323) (.fork (leaf 136905372803301) (leaf 55958169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 67624193450011)) (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 99513654485013)))) (.fork (.fork (leaf 4596271) (.fork (leaf 52231030431771) (leaf 4571547))) (.fork (leaf 56892171) (.fork (leaf 129207851311203) (leaf 55056939))))) (.fork (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1054795642494563965795006758954))) (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (leaf 123709890928845) (.fork (leaf 911196409186092209084383756336) (leaf 53332287332425)))))) (.fork (.fork (.fork (.fork (leaf 85218258313243) (.fork (leaf 15935627749403353115) (leaf 56138415))) (.fork (leaf 671) (.fork (leaf 69823350956087) (leaf 54122937)))) (.fork (.fork (leaf 53331750412365) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (leaf 4473301) (.fork (leaf 455590388467) (leaf 5218380))))) (.fork (.fork (.fork (leaf 53582199) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))) (.fork (leaf 470758843163) (.fork (leaf 67626341195803) (leaf 136903762026697)))) (.fork (.fork (leaf 89620063739907) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435))) (.fork (leaf 139104127393965) (.fork (leaf 87421577486363) (leaf 792339655980340863884071403552))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 54680061)) (.fork (leaf 58384669) (.fork (leaf 4407803) (leaf 4268551)))) (.fork (.fork (leaf 4506085) (.fork (leaf 4522389) (leaf 55433817))) (.fork (leaf 24740957888517) (.fork (leaf 35736342700049) (leaf 57269049))))) (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140))) (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 4506063)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 476799378221) (leaf 4522391))) (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 440690401997)))))) (.fork (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 68725718491165) (leaf 38655893521))) (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 4489627)))) (.fork (.fork (leaf 48185458718) (.fork (leaf 127008828055651) (leaf 55024167))) (.fork (leaf 137997233119291) (.fork (leaf 1247920940039705221737177612408) (leaf 4571563))))) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 69825498701855)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 18143888220177) (leaf 88521357615255))) (.fork (leaf 467805692693) (.fork (leaf 4456919) (leaf 62129722466349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 460288582399)) (.fork (leaf 138001260044443) (.fork (leaf 96217938927759) (leaf 62128917192783)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4522493))) (.fork (leaf 55777923) (.fork (leaf 53746059) (leaf 4424141))))) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 68725987057741) (leaf 99513654485043))) (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 16223910910703919227)))) (.fork (.fork (leaf 56711925) (.fork (leaf 46732801155093) (leaf 47245819920))) (.fork (leaf 4358465) (.fork (leaf 133606032564323) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 58384695) (leaf 1158778375661147563935220793428))) (.fork (leaf 42414448713) (.fork (leaf 53401953) (leaf 62129856897103)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 56498907) (leaf 140200551833775))) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 114912858316945) (leaf 478410187567))) (.fork (leaf 131403384971311) (.fork (leaf 140204578693311) (leaf 85216110813211)))) (.fork (.fork (leaf 16084264681195659291) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 442032743119) (.fork (leaf 1030033819615609698666218192928) (leaf 57826173))) (.fork (leaf 39192829977) (.fork (leaf 466194883345) (leaf 4424081)))) (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (leaf 58384765) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))))) (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 62129856700463))) (.fork (leaf 16512158879041937563) (.fork (leaf 463107498759) (leaf 792339658304644129070137147424)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4505999) (leaf 72020360470531))) (.fork (leaf 138004481400955) (.fork (leaf 51272843340) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 41743278143))) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 1178595087880760525202285363292) (leaf 53328528777233)))) (.fork (.fork (leaf 57252663) (.fork (leaf 1064700371882249584611865968686) (leaf 119311039013061))) (.fork (leaf 16512123694669062235) (.fork (leaf 56335047) (leaf 5014111))))) (.fork (.fork (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 125906229502117))) (.fork (leaf 476665144109) (.fork (leaf 4260121) (leaf 54628696190)))) (.fork (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (leaf 440556167885) (.fork (leaf 4538829) (leaf 139104933028021))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 472235418401) (leaf 51132995575837)) (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987)))) (.fork (.fork (leaf 140203907735759) (.fork (leaf 4407707) (leaf 54893079))) (.fork (leaf 132506252353681) (.fork (leaf 137997233119339) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 128108474425541))) (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903)))) (.fork (.fork (leaf 4972590) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581))) (.fork (leaf 48933972287513) (.fork (leaf 16404006515675783203) (leaf 460154348287)))))) (.fork (.fork (.fork (.fork (leaf 679) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462))) (.fork (leaf 4465183) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)))) (.fork (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 4555249) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 4342045) (.fork (leaf 16476112489837125755) (leaf 102814740275227))) (.fork (leaf 56695539) (.fork (leaf 29139004497941) (leaf 54712833)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 4555259))) (.fork (leaf 48930482233367) (.fork (leaf 4440541) (leaf 53385567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555735117) (.fork (leaf 1025081454921766890906921844766) (leaf 136904298930391))) (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 1188499817268455151218130681952)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 478275953455) (leaf 48934106603545))) (.fork (leaf 140204578824415) (.fork (leaf 85214097530899) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 43891023967) (leaf 441898509007))) (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 140203773255855)))) (.fork (.fork (leaf 466060649233) (.fork (leaf 133605898084451) (leaf 451026428647))) (.fork (leaf 137996964552763) (.fork (leaf 4473337) (leaf 58384753)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 65427989127267))) (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 911196409186092210183895384112) (leaf 57072417))) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 85216110796819) (leaf 56154801))))) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 62127843434573))) (.fork (leaf 140204444672215) (.fork (leaf 57990033) (leaf 4489645)))) (.fork (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4522453) (leaf 53286355050))) (.fork (leaf 55630449) (.fork (leaf 5218508) (leaf 140202833862863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)) (.fork (leaf 107212249784323) (.fork (leaf 4243741) (leaf 46574649350)))) (.fork (.fork (leaf 4538849) (.fork (leaf 447939044063) (leaf 123709085556937))) (.fork (leaf 454113813233) (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060))))) (.fork (.fork (.fork (leaf 130306155323469) (.fork (leaf 62126769446957) (leaf 53332287299657))) (.fork (leaf 461630923525) (.fork (leaf 985462537371051437238592258062) (leaf 445120127705)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 577)))))) (.fork (.fork (.fork (.fork (leaf 99509359386645) (.fork (leaf 4563499) (leaf 4522395))) (.fork (leaf 56875785) (.fork (leaf 46734412161093) (leaf 133606435217507)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 58384737) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 35736342732825))) (.fork (leaf 88521357615247) (.fork (leaf 53332287234073) (leaf 62125695688749)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4366867) (leaf 443777786579))) (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4555261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 57629541))) (.fork (leaf 53332555702301) (.fork (leaf 4506057) (leaf 464584073995)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (leaf 54843921) (.fork (leaf 132506252353737) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 58384705) (.fork (leaf 130304812884013) (leaf 1158785629363652716749034913876))) (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 437468783299)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 62129856897071))) (.fork (leaf 16408563441617887363) (.fork (leaf 132507057823917) (leaf 56515293)))))) (.fork (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 7129))) (.fork (leaf 53332287348761) (.fork (leaf 1262776220732490710621275799678) (leaf 85218258296859)))) (.fork (.fork (leaf 16079760531812474907) (.fork (leaf 458677773053) (leaf 871577492225609516479219892256))) (.fork (leaf 657) (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796))))) (.fork (.fork (.fork (leaf 53975463) (.fork (leaf 473711993635) (leaf 585))) (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 47832447000599)))) (.fork (.fork (leaf 49259331630) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 4555257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,15575365796859967,293691324573691975774181863945449036880436891731,127596536662731886680,64095750325580225478420028559452,64313627772494452406802274422877,14383355602767970,127596536630518583402,8451416384296620163173814381,2520761214370643857659362973193361171401255171199109,38133178422389894449331625460338825,8451416384296690531917992075,4586521565243456971681755225444324577451,293691575021514029584890972989160106661840523443,126803903128046244029,122368679916897112261,8151540208397254207411687622,3822993396831870252159535780039,3922040688347417082706274947272,4001278522268382470115626193097,36775956682,38386766027,38923702476,40534511821,41071448270,43219194063,49125494992,51273240785,52884050130,53957923027,55568732372,56105668821,57179541718,58253414615,59327287512,59864223961,60401160410,62548906203,64159715548,64696651997,66307461342,170744811743,532379788267565926605389516104634592,534164660119727902168781272603791585,1895449268450,1901354979555,1907260625124,69233787912823995723732744212727,127989809984170758393,70363060031578063471875343061251,15624128417435922,15575371702440211,1038482444534174224814358,8507328170868614942659023153,125935917858995441980,38072566459522385006671518928236027660276061,303476245283290184458277218,35966588746435643859745728229281171433951589,2414432684999603164378172128834202668816877544903024,1761687081329,65232436786385990002377797505398,146312696183,170726461816,305741993610885359085577106872766697849,150605435258,123761889660,145238757757,124298760574,146312434047,86238722273439383881367815941645631050595296612744,37322139533397152902651340084777356,11285402223239670384301947193794464793963794832,162678575505,54766539154,265865153430275551564107400766810493331,1742373334908354721985746282562897027502485,149533659542,121467850038112489879,293657231002785433107650541516781233159794692506,118260847290719539612,121467608145554379170,117432083801528930737,2406394425977938345304257532861988193926823144427958,121503834853592469945,244597424051107799771622916636940865991,4586566354429101257452281882572462297562,252573684006177816238196290913606439387,293746265202859569573375581646110209364560286174,300707184747099823988638490391571450239865950709,8153984033592630577723019768,1044975734498907775701499,8536345342018195735300641279]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 28428305501246816623908866416267018814747767821914293031645790208177769814264052310370413210357262834427810983030372516791956607689304318491561196707890048416521465627529684093519737002184451306820046672877068011444460219386940460540999975676690512418579870898902028934474950732669518707445656201656471229633509991523220618485191906446285694359909826080340736960868415368728745681963324898037677916316890876883600692038876546323514015856750061675426718689030978538030833193055946732135162494070404088318191574240676217510537164831663110736353561086282727937047098576002562276661538403192132225499886894632478805762294298482021531270094696689462457292258971511783293503789579522973528107444696095775123266330956223493198701815548252768993218213788776102751057525731958051597086796349226417853531105981871879206517602073965838760220398843980888490064025820877500777007841322742789908759914672740446050181449668224089823018341632888093382864646834188172279827302404302012448470528416249624819036214813352382883264612303697089169426503423932274581881228477288619025059031183015155426919774904740154419049177968584899487565656457816060597958098718149084224712405445145149978645382909901983554782059292962821547844297144327747543686037849226119032722661544519609166253750961283687996741439218847868023020024990192666270383109796664663722488470667720339854091991907859986168125892620610347119825914338437129832551571190243773896001835557353253908479310668817476083900231177696738743589067895401536555510666661816196723755275169070420390092347154576538756352712219320649098436882757141929785294645544767842038379298656359594104238522759132005995401626750162325926246163191651798608199057977294437713302199442408943587802132651374218549782304302310588015402278580876205220999534466838749318856248942817794980840296811050421131529152195280485729439247138882557503358411301959655094133204545718273778291159532748602936946943898034650138238293595104155062559590131329793106147166308304385023114022309245377768685277807612109019749850637671301571423483840296683158632531407895322675160966332354753315975595096083657553374906926983765330887752010551093167341400226870194370826935374649487730975971640111625619171843799633625764932328803144281820395769394019363855816149651008495460699801478356950910690760147773040086160289259125324599364394511730614310838746683760638687604533900799912574365908229017541458957593161920823564903783025618808059899415332622809156359928321932503065635334454640733307036828317750009212511205345320355573913083844792771556386543278087472724728535363828892708441801649850859199657003671395774115290764031807370794455330097898294969628754549023780863757315912020103788428244630617014971181993803137933870318311443581907010509913932181125343520201044420409319125790322343258825433873342222398903405761172906346269887790580062559315627739015178189834535261671382953076291975485535663511488877107279717756724342737037759984005479876386835207503368836204615760338843435949638954500954690052752513775201397864428587597490463850503894162728524185900653233986771520508326930073852687278886969425104392141001166717473593877981512588564416520130090)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [38067121897598018521905897207672277835813394,106551312390378294972997,265865153430275555696232120871325012569,148461097562,5239587539930167115977143159037725981591143891963947809101154073511252201872396928,1840079803009,3644632100508856551023087981193,328339924373105307060460657119346496138,43812342201985809133755960339600011,15324652449206927,1797660381842,133426549397,15320253865824918,145237709469,1798735696549,311057201673539447808240220712296157863,148997968560,126769088193474859698,1846523040436,121503641340619854519,1834710438584,15223485031092937,25151980588367353846827924534792906,14634074856264395,1786386158285,14682447462109903,145239020240,337644682622688423273093138116352283345,121467801659600868050,15421421283807956,148459786970,123125328636371276507,15131114779874013,119089606531404501728,126764729727234609889,38682501290526603175637321275183071092642535,147386503916,147924620013,70581075010332554258768285504241,567179788214572678761046820105851645,147386045182,123954087878666982145,15025548778312450,147386438422,122296565148254540570,127161046494980150044,1051739115552189626389277,8398524109233535368553403166,8345329897430965788102202143,295711850489736188815026981982460530712274637600,126372767029025149729,8371927150906203168004215586,297674348734314108061574617674415899974549213987,299636857867927768778153084194358707053406556964,300618112434734599136442317454330110592835228453,305740289611161949215212099532488086311,4692738435204877347167925724912043529005,8451413137669663190292730680,125911339834,168668389893294801499050938833974037451705407354880082219851,1041729071504341245629264,121503834854666343250,126764681347112178515,123918058929422537557,124314230557874656086,8451413137669733559036908375,121936281575574475608,127161042247548441433,3367337155829698736964179202906,68800059097207241285036877648732,69235813985132034476676201386846,20402606946,1870148244323,15122317612913508,69235813985132070505473220350822,70581075010332608579074835452778,225985960004830868458990729612585735019,15623750214062958,14981562944295798,120674974606304744312,69235813991036703948119510979453,35977854618557307829470344545151140038284160,14730843690865537,135576195970,69235815202176403069772645077892,69235818830280045900932190638983,36854108303537377390136681090593521368372114,147387618195,14590089022247828,337644682622688421649509443652269511575,303082401606292808860307489078749959065,15623756119839642,121900248380509000603,54762345372,129132827549,329669314667782337754436636782372492194,244597423456874819511909412645270721443,212692056859965925798992848435893015460,334986226591506927531424716490396046246,46710264743,285804708894783799800961611401312801705,285804709538530755002259443106014761907,148457952180,14827588903343036,127596536656289436609,4377674729290290404002019519845661512649,300614932836298089887439715681998268150667383755,127596536630517535696,300704130372574341644990443141095142688399922130,1038482426519775446143957,69699441631523972782483849450462,244597423605445758851427121000583959519,4375831219714383551005257774927097992161,118657212436439765987,1798197318628,1785849222117,122296560900822832102,1051739561584473791108071,2472506591164658573611606726467213617976010170536952,576495316749756603471949587488773113,4646336825053666954309271387596708221946,14179337922352123,1864239780863]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 49915104157946539102023321828775433530552819483154545340607626690021426285393307876085880205678958973506390260471061396061597845504003783363436712226755581696798109336589041969702110075392340140017107879970911265405113560698728561334220818953485542049061943350415486922158360382597210998831639039434421430961030966810662904501595401507685803262805587650563909836645623540852514518869847599593657372726134655883810657837281687926803067072199100184995781754570477623685210697214709973541328177587339589418762485736598774361379850871383818193347373920670272609846981504622996302886231330355110932680888248895536374347640228635776405481295196015811262320286522132851268253503198598758474065923638621584836292290232810472479564793164421079883943173063400915657295940741442892067387917869699481644548894129702808902334376841105564396648921574773108269250696995034624099981409084028219598231677767571284422103034525710814693313348847573360157168930188901786487756864440083250765611651608053675649219307191811300377096317372382739708497504305804120497048773388689612122302324764636527870658254945227827458945589935588192285157946275293600954303611454481527083724425451087848311158121629037516844801004257303574699680989355919285261070463448609996904278378878270974572574119833188202829707636875698237506325609500087722836129566234932247092865687443820534343439775268508230036229580313640255315440648970060651963450108918964132456892446209243654220729914459903251598448432732736977765644839137373822643784941696585579503673180101842468389062899010591167749436221512254375730201527713712696462079395039233192688787263369053593645288733382279797916608418517702982426882257748708646228493260038516360304748993726470042207231520789207208269611175310174688503883277203421108540486709541568479956512409751535444775941057295041172507643232461151118002465277490678315488537279255133109216868718607798581580220563996516384134173028497463655132304076707361478939796109693142455198114530497289389727199893276288051491738604922667147361181821799802540632806394512249028077674917918165172348172445282640188473884935980319085873758759078347912719112296039791157473909298911467787398803756839858210180556918668375325725526784859668774970724622386309671523687978760153393932973082957153120007251008474668007722937055806250643881022555695405051549101083851431347307127627637211058709162319984757017552940795501297080315909721367383766631126990616113345685652220625654349201027296538165122862705664397938287426451556086908746252215355736375927916719097849858568722803925630927701488732136386620738171477574363608077586095159514265715415891262005776319217128749151459024761790584243179216475392411636527690963600346907613338846554413791807287526708076555693477447937726406013154366155110676032927707444411838311380716395447763538071307300958339736540264416104622377839989937957535639742045502887138306945342243520072455112153226334581897041838119829888547187648555976241771765760635679653627351577158561645098448155262596014076622241913384079475386101359393343074366190233755571459841733791500831991276556154716781439000121279540350051042050097977509390179639974847188774690987613262838510250288573988007037790357037104108132827557203749245234696333450113643765001224489166412145565393948846118713951016477141614135424634711585934457808332260201)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37484250259842012524943799266415637,1845984662551,1038482372476579113145368,1845986104345,1857798706202,1031694024579704590013473,301819652241779611036573086726954787344142668849,294727840996886766538937549241667359577406018612,212692057483966287548131021742082004023,4361209711760749476403315897264014201912,3070233959825051595828614075449,8451637450077511537241461821,2504638410930206115896554092240310257161285,294727710328457868898567579305818105778412819529,528804914539719176862746821135537230,300704310041664075900499151802887866662015571023,128386078372599272533,2480175237227042173164908232286319545357493499696221,744508565767871952549904436022708389450994560345461709258871310259171988608,762066608474094492163469101631426229429289671810262324472816753337773954183,747269264306575523403208985062704286859234494173929015698548301401948263561,25963385847162481027968570221171877,147385455783,4586521565243390470135991539815485871279,305741993333568655955527711118776997040,749588251079109807497456416337344280183998576548979113763470928087888270527,4338039321449963725856814863552,4337971620718603565688125330625,2415140153829392313476167452094342808834023645877444,35988392737945631365681512528104667580830921,274454940333379726998607056,148459984081,123918058931033347289,15543226270400883356054631669313390272984706708564611472328199999436932267230946759919,4912455596463784758257938601200,303472702211391326654403829,303467979844908465599124730,69235813991036703948121926898939,8451637449356935600889206012,29857420400348812579478538015905021,37970849813664483375029323816408320,36997363477330665144080504037938433,38620193939783666787487944146785540,212692057483891332819095287234980484357,3961659608259324778411347678471,3644650234838908665829292250378,3248480404358026903089244673291,3486193907448908483640414967052,3486193907448872446047302980877,3644650234838872628229737813262,3644650234838908665822849799439,3486193907448908483642562450704,2773092081736095763897082582289,3486193907448908474844321944850,4516285765982939033117445461267,4516266421989107470946063881492,4516285765982812925730270483733,4753961791930654664802058638614,4753999269073784576075503768855,4753999269073820604872522732824,4753999269073820613670763238681,3961659608259595000986596676891,4120135278462438794664872776988,4575694797429831507103957062941,4575714140242945341170752361758,4753999269073820613668615755039,4753999269073820613670764811552,4912455596463820795857493038369,4912455596463820795857494086946,4912455596463820795851050587427,27585315112239720600590357585597732,29856974738307892383682901658998053,10527187777519456040206032219439163946605876518,8451637450077511537240413482,1762224018733,1774036620590,1810011362607,1810548299056,1834173502769,1881960846642,1894310384947,5486784809631421341623958738228,44785719597174923942692205560665397,44461201043516497215909049540089142,44947978874004137306083783570953527,366884939498227134916754595730265314616,44461379309302662587322272380753209,44785977091124784314196519618745658,44786076203709068153779755927016763,45435113311025921607346067968169276,4736716620114328340358944851130610750781,352258076017783333585737262795894166846,578212002633638396551788109022762303,38803245693227757678421519636638503999542592,4736724327786593931330864671223300691265,146312959298,5397653126802873961831221794116,44217812128272677170821682524656966,44217990394058842542234905365321032,7883151592712914041070687563,346276550036751212157670131024632616269,145239807310,43893293574614250444038526504080720,43893650181148394655126076870432082,359576944572955039761373216648038552916,5556109451831402637018309694806,45515886342906384077954306606962008,142549751129,356910374003030539140900587506875372891,5437267208060006130627993769309,148459918686,148457887071,148458935648,5476881289317138299424765744482,44867027501375695995801217406473572,148998231397,45029286778204909359192795416761703,45029465118952888198867122942449001,36723439874639479528638573882242536914818410,125539552712201344364,126332283006326478189,69235813992955435547764557419888,20449310455469747492804226053482073349324229688070083954,20449311916971384823707144257171741768885707860701451636,123125328637445150070,302800885030518285453318558890430754346619901305,124314472455802131834,127989809983096886651,8615846824533484254498002300,118693294010553800061,119053577582696928639,123125280256248845697,166441856444660025612660870463671604202200904167247346505092,301819652241782613457116206974009190088104285576,301819652241782937975669865400735973245198603660,20581011483265365812923773806662305674133682340329788814,4542657041382540230140409335880746472848,4542657041382547483695327023655794906514,20581013675517821809278151112196808303475899599276840340,304763350607989629386302140837575629668492973463,20712714703313440129397698865377040628285352251536545177,124710789224084608410,125539504332078912924,4586521565243464228630873813984763254175,1390408488780130127207148487372956142469357731000382845790295459,125503519518209742244,125539552713275217317,4601143073207005451210001295472451392936,4586521565253371375722615702271308928427,8424816474508384708024341934,127125013299914675632,127989761602974455217,8533633080181671171888518579,118296880485785015733,119053577583770801591,119089610778836276665,120710959421247788474,294727530660695983395373015854129989764610364859,7991968198422224904444122557,2446561234791766005563897033066152265645901020763584,120711007801370219971,2446561502400708387931374731495656981141777151006149,120674974607915554247,120711007802981029321,164235002993937070758855903612422277740481569451634675783116,8100778310805555430850565583,36483881088327079429238472460357376935794129,165313915777686151290068457907007455664803514138451438048723,2447661063330048514261707169988515966855513099670999,362234426820674038155536112635136316889,364892882812243869901343726755697006043,367551338803813701647151340876257695197,44461062378515766234219331624277471,366884128112706469727761943774568814049,38620203875944978200125131056846307,3961699507091521096030601090533,3941850149484205748954369037798,40080557174451331428278888808519143,32940752769724945210555534957188585,212692056859965926241804784798297757162,212692057483891333704593056964489418219,212692057483891333704539002773038962156,212692057483891332819095287234980484589,212692057483891333704593056963683685870,25800473008111698387069222691640816,1742373334908513216996843922904568436856305,40242836263157023957909402906170867,3005544026357473576047363135114132470994421,2967432401262328468139465179081774431311352,3021877579969678622293605116270857345144315,29856826167367814509814035403675133,1742373329796781445442053279204232385271295]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1864358198034056451856364782514399485692965841619996196049374098902185055849778916025448786353212735330176094000375247311644174447738318922015108808385616133860184295657095521059865189257290910369727252671531006359986737594644790327200924291230082809338740494353760213413317048321528776285817119173354628310235976888156474890808109668152125785696499715549644292229121536773889915847308759444429249643347834728169050862180536682750458325039110880795956453369270804359241811375080194067090751650779698425303721512614413801321387954993434151720308747446946247854004031302582114460134451684761717692654061363509540694601018650699966762619379388224984002011355239529803447575216123826791405702410049169172285256940494992791062371308953182202519350235433012830598873660415488996843105551252940970014384649970887821192973763114911414014024094164560815831801194022123262895177276124824473277993682680922231791918693773044320104952587743951340907739919557420359385428694232961118983883654692890233857040578907728110968610156764489702609048017756311715152221647164216089316810412555599444728825332999825109735533485792460399564761197986506533179639997889748024829714661147076122956321154504023642590855297907022649443726704512517329898352054093117460096761532545105200788366922506764257054088756854337971834640855956992114441832206119000735510232535497315598409317867655274903806165117233635435803712859788313895400167722336844661979209643827805256431028933897325529215831084477593109211236087485866070910992221634537651843500295155631523600323534817704015623800893092442271531640156723909151948286873470917179656016832703614310725046574505092083507892490349609101602940736390154256315878758789365161779883774882338263977669146209611371847731788887186841472826658801831416925782090675882571976556532338004683363821891083506262474455562418335118817450625812433255478163355385747427569061251107855227068492021845779650279027855681348610428213700428881324988524454286962290049828543316440694094516964548820370995410531971335020158288123615840532079721324325440798246736544428417582060171546026488495855079553652463011058356106979333437162897708759527246712525444104926953151024915407251649226193776821400558247912200466290848247230214692157466634981755566355418943194156709964258978145472436881306132389610172102806481399158526680694672846319238780499829670250473605935211557604939629245564826992749597049138529298109663797644759514714592980824249570774429782491528902191916025224314893591182132463335729283260044940684573911743006191894914056244939725095564869905083857590484929426824360680828640698508314387269990992097379974239064960015236625493043636814029996243772735659816059874870768239367384794309583089852991121812716130358914491744875667712005014000396189746084959545515621298184924630948054487418051119220188462174514613702879072484856446921930994379210847761323621533786538269405557091826216832535250501884873839548771175455215285083472470985953427456083347426451755838990325533597091850041425326250675606235223819698690818767042885203747348161071227066285137674189640204365555068512978745609888169111659329082524762848464137438586514365331930425899381716586914614642455002992873133944065562058401434582531011705036756213594817101934248220413592643776690963196174345013786743878134060469979729888742583571886056804965727735626554727091592282143913042781669070155173288822490042087551524349571970477536970305939986827797952434294979321361802414467595261144975773284953669738949448632984185006886969067113587879269302994031463115624813900421314014053879211156506991536512963113444482289991432472038127775868800260356170578188841361274605970206699236065925828529680849161545204268)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [7991961705168306560635377155,2415140153829392313476167452099065175316893291091460,20051239430799757416204888411770572072635895756970104329,161562561265186265542407555804679094021409064408442640373264,4331965722297820351919035619687671109139,8533844406189608695457748505,6182239734909627674971512191804450107031949241447647560993131516598455191574056,1363652269184005186959019733285678909862004689754790697485047344,294727497991594916991603157972473220140468639289,4542522854356996415675414636410017584700,1051738321682768973370948,528804597627069119805396446959736391,306725816185460810574775086749194765570157680202,4601143073197098295116248301415473092171,8615847119681389467405227598,291121621600943313329662244648699139665,32453915548341664379848678221157970,559878120757249813249022404762637909,165332871425423051172964952794315931615534897363987682399838,174754282868172857130928907310863842845698391074362091935332,7965372125988961606546855525,764164739363518823554849267413558445166834808937831137238274579929736779369,565232676908339335781865885956937349,36711272118320581806446543124420628326749837,7965365632212632336587396753,19778829772164574910305482034186786754135706962715842196,19778838906728214190036965792349276977085766704342079125,1051739150345117590460055,7965365337064727123680171672,8534839054684247048303482524,1051739150345100408493726,536331471165347983835383557687187104,547040583436076065819227706366203554,28558900526089675608296515823441571,572681550304903623136524536368699052,35536604094595250968443156842616493,2414691418234507480277313470371260578503800307947185,1327737144780597158610946382854505159807840409327990333755201203,70580908382810644895949970020022,51297048954964800884872189826266673581152172151820162846462570845526315992770254525,4586521565253371361702729918281860060866,294727497980296154479087356019795105850704631497,11419337388782862133433679385254827665741584075,319035490701515104604555241607916426956,409406405097947717379163729332597780584618727522636037580249877779397156694769665152719,1742373334908037798454323831012733081786064,19784816082871082288658444327261601061099515273967408852,4586521565401924166416975551269754967765,317876188718921790901629088863432749535462856406,1843799529710442410137669069348671690818136992258490402638287153847627948867337136564621723916270933720,8425041082045989695397926617,69451851452853045021351550752476,1038482426519775445096159,764164739363526657402385843747646732053298295210395403558992830870046480099,6446390438482316129450154385979079130681976015934824428710994064537593814554344,51800976127325924550890455580335348211556821269532659073394074281580981293546575595,93319692922339490690746725733816592309231585708801972876445947166562028,420225425039073637306765185217783672719416461126158051610825624722360526606440327124721,44866938403547513268572036190738163,4601143073197098299838614784285118306036,529029348126754341461529853155186421,35498386128605924317318972696880671180822263,120674877847670691576,1845983942393,124710547331526498042,744839849592505244950031950999182773899971703815725039631131092875170911995,739981020164370714085914667842168050160555725563982531591335340347914032893,29856826164950110498593756398720766,2504638410930206119524807686988434405168901,4605853704214067118594137050649466833114773877073977419617516739819804996761648952547783923668052158722447116,679527388342963354296025753941142127647600766101395215,1041729107541934894618394,6448046857969598957608736315014064979041818765777245231191902242357842610591525,212692057483891332376265336474334893863,317876188748829664215520444113618378507552200489,6448046857969598957608736315014066227910789753215409630250052520901029483419458,4736716620163874957330856627724289185612,1048517509358860717889376,69909257002875335211928843458402,2415424210763712664900197061250953437433021163738980,51303043724493808999075451404197639755660330696612579918122021566186042536610600822,162077407919496846952233909952576117716983253712210709550981,2601575936924631958980493776414581756878455378656681450827413100417714612046729921270229788881028279299285527147969756100305560358372560181235,69691379555961108270352457865204,8507248038050211569595914230,11319144038448095345706671778823584005015008737140148907186079569914,588986272737248023362408218015315812543055110456120850773249872349021021838722675782311084748866652092723089314986777475389439]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 98485212962401089754840714366052739737908380657899245095660083682823517295038286539447066713256632279153012766200460449211605623842353815286211403489024404760909487369885471351699508516718469687088427343545241509663742696673849210082292506528788621217781152850743064087086724368526661785668491824804044150794944279631044758659441235022193971804939451466555062644378594804048410042135976625936227840410827409764178576751746529069425469438528517241147405722368287928820559021959919418163645017535667423305499457200887493100764048985878273774807073559652968099238039758306420584499596497447003720189109030413917690525237830795335986107161758550179706844285301723799809441010007919255483686749354432050801457207561879956279589323379403496307911378954479026631215228901773268273243225463464403783353563096846632435403129089402030944425842324811739485815143032380616029122982730979037655720590058818929954020862659428858504661836367339638455205324364192223130520823663941113339772686790136509728863328806225461502167207645741979908179521920321710003889622085406274054305392089585250087100640365756628626775308951598144192440114480607881618095401064375404338112863516558017210334825209311203434059350691433567856061229166773541536971105332570434041212093214468676215744876394197457274956229475019164516314263715475789063220329405881323531334609824485801295398901001102512888654796175396728059798224001026583073191081773911628624833871652525973741559179001932281592192491891955996521166138270453358646205092073854785398705603824280861076388813854725597428804249500399490486509878508115111050512465922801486083113845098823484825170442351118515292955254071466717116473377282461942454771175000024852789773308766546878938587657980182272021453597768174060969653304183023379062649740886851415234573431936837724246970473981413627276892579377407490525972110132640289501736735671744594040120092540094174411016806137776939815389154712335406486114095217106098392721553543862770686588665391482616114436405143986372478849002491216501645677056525193197706678004731050054020649620829065313097133209820508794129552846773873864267887285647308480227615383515810799550319847658123475166293569322540085598564285236189883256576214930320834924433894580997025523710929185810629288072509405946284298987644620032273292610639093078759398073825328868799654279862452475212574962424440653442272527347877865368628594146919697786981680863365110266677688291151928634783626629742297394443652276009195209028492309989154485825550999405950702013066078187468582252326991064783432697934128265093634877403257881530575425902619694095145957919769403977556586849984658249407954657978618619674733318146487751360204467422984003423886891491052143754117274782897153549567448784476449581901666121294040855257901686741206759308912291061824837675536948904507585829171306322096948019621702156266999047057987800974792284039452648535469747924232823005392238021389620466405130858275195615299120720094277862750088603383884446942256655970457695107823820374626200081102318503413681123147232691374171144263426656447246475859603108020318564535238)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1354810824476681998249876686641926335858660657643872294492018820,65252272841234244872074148288646,38803199172519208186006181361863183881869447,38803245693227757678421519348375142498998416,4736716620114357355759441416728324380819,231021370558787086704661633832050329770739910435256342803381994643943793890368411792050477212997791,8507248038050141200851736737,15758969781257704528927131194228094501628171816001037337552997440644055146194127552580747399621039039289512,3442486681920070427664923072345197024143665842834873582608552441648463774139017651988568244,38803245693227757678420338630653635521321142,8663554595559765987771834376095824843910409809690274933627968564577535505142048676113813466653467037651162099563468985,37212347230356599942544404846900692026562850,66684900973259550922292561885864003675101815813540402844889295984547945124482193823675532142418218511492634547461174696241,4736716620441173526130781809301693176114,1050798922408695843338242052221040413838389674289445666063626538035941620023782307828207168280357063999093509036358,50824982347034607838030043618581395100705086374059902039595454,38767637589205986010493158017655735019862573200411801982273185716865959883408389897929391190028613003144692192874285071834835683744199,1742373334908651827593846518181374158969288,212692057483966287548076965351876729289,173312598803541241695790888335986027169649144909613368496926973385436765262408608577057969887738942360733946376803786061462477260,52814989878483836185801756147512354087872144158901831119935495067028600167535319518,29856974723800044138110248872810975,37484279947431151083997409745246688,66797440565925106888756683446758,4646863663891627600460940204167673256424,5960606439103888028337204237934818142266311594389629925586227533148684013378038,121299117040482936918447387053874072358675783457455694030815361523670920621407970598802795574385247639264401919]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 721832766529736777661047132588778903579217387808058768058855020389802657836993808132101948318134548375182235103698609839400318802717028175499069433075940808543377115333605626765725666322608402355756348712834945075516203444308074101966180304460420412280460531434959826810130220001088289293686173965212548348522539649554324422680719467501172024251665241912147357260215955046453074663449274268456000923312309680827936042959013349628663283762930424867719124144927830259805718738431079124557949829724396771589495707333213750707994747030218321908781620373293235031614222746794023285918296190600273021641654500772524964840133440626442515541552321079577158614290781499899633033923788344739608497240051068451616646593714325014480335703088488449853556013348430268524900343764591799451194503623975372567003019724720987000728846665912168023286887559822390842694538009349858318577498465047345423475454498861995705144880093283058637917918222165226533808957594800932861148556817047848947007268987604681572589092087502888391700356508302065077251165511886058562830777863328055740923086795626704842058737116376573599190684537473295995803711395549427366710035526638812634609146576160587498391385479565817933157119806536204917671901087348885360100738589169670531448851291928121194798004518583307131925577327361532595687259194599863080859542241680323300430270921308330059831985497465607820795134882993490800452458519405964767701860698477086814031143415061410645902047127843310902001628023074764491389946547509306477783202993072045070519601968217950170527173752931950329369414659281234896867442041992089594547944461721035595669076292400935404438315978127347351485713380761282602191255050000375600203961098383487559514848672027055055523730872304921036809427016866325923704201906233560925900369805749559232791181273002303106221422367042362430687796996310054985233665197088975889138734974935381521208694844313536104740078789507549996871485707716990094197283963327225332658041372038213542874507802085366040007304314060585752603585719598641554623318708944688480252149414372041743490816371062702553051239171909435914467133493170257841088857899559484009026709213936243034448844306777777343516309982269314249378074585809320332181538732496755874321679819738647926062682714494594656898823074544640669510765030660240103435171476645378765889568062811017344359051165450641573224305497116620283205416004014279915249398220960228862366283054084324099751236325240152469191432832877953143148921407695367048054480398093354280706228909879780271613250960270792310594031324951778227459262699448883173570469308712611250033883723986172026778069120947008639277486691041386843385720335098085360451046902453581758097569373288428492007273699145006300838160343046569252807828962960191956368238296718723732757224819372479302470957490676670870367843533901137324)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [567245862637950685594807562069449217,290802779165539732007477025661066077015424211468,173312598803541241695790888335986027169649144484624902833495543418754400021519726093728535490629352570600068402098125899827354137,6180453562955180308791956181359974074228175438461802655332317676595742943320606,4605853696285182970196321380747131511228910171274924701802382748414368484799178856098326295944945629090912825,727613090710923831584131376701027605257117222093781036362852102580805409373,129132567138,173312598803541241695790888335986027169649144484624902833495543418754400021519720977892941897840657709716214115223695679062907596,1911602800312831148085484615436650604865857691973845836154828840521731870222872975705525541494161775320,37403011669403698552559447717485274,2604337348567827428574917052485071349235388896385758,172915618708956287688901032102541580447514655686025714915472898036870065186646205612234401435041586408496106010045046469338537912459890374989075028720,5496763295006520285603437222801,6101515805681782662077579675007567015220727167486469277484712292693148329679766,314495450295464805064412517044498210355675770018185551255251302553464696696254224351761696185963402894286265662335398476001913524268932005,11630811622595890897511209931031470927315411904835122663841187162141907229427033792651835629091679795221198697376637319756515608879012802,317584514873721134349247143228022229626678745801106653011447635899982413670736165525898008151496898047919506379162029732219435581190544324,308408175979489097356061930153436172380464023622429262500393822135326842658304516743904846136235633032714879543882919235808561235629284329,38389493777093077325988367422645070703074389064578447074559538919893365240466305341457665585998058285632639615943044085437875783572479]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 893694956049306149073765242259344803970348805816857814094016519881739515912260781770130022884631964170173784476554919495636436376877650829352136015225171486261956565429814205463819457171162259830822207630206580060821883625254432358103780280345765880640828377809037674456865060089585244249211856199381069517331855861572585056521465327909051377310341235673525954544084362579686895073112793317664269403117165845115898590213747778553000788953552124981962708874265982382442821802014253571646409388486019260159696090765715343623407712520251219668253690485500945443541672157144301568888942251133571379318216644734799412793383785386803269306262118700259589452734537089975904315395449697621778557255314186912212555639676545067858562632020751060888350432385325976912393778582462382301463991255274016065893599636689888588866678425526776472304225316431845846917700150194213735247729164816992762059185167524806340711905042954370490915326788910611509377937454734200905189973922982458735256219143025925444365702884282123328526690473666253964053769047002505817180569104576495602847230345023204764372537378371581236755952560669590700908291776661679035879543373918703909316686477181649694117512745180243538135689068874466171291092756012754411851951395422549916144281569259366693678637781233678044522116895811792157575955089437470092807757785212995712945750675595954849725278211907555249048886909030601925956301261006108088813515575505538611712022800229397302412232427092747121579453360790441741407430683068514489118602974496179602593888719719975407427360204410591854133350791039721610284331264849624161789441998065058622661904897341366447691653540382380883618419794643227346579143968023288310702126825626977764436772921354373046027167265973762641032046119317746879503285447775803924658469599744426612876827941881296395162634887195045837549557481819060757154489476442975665163655397523622073100329527320953541577596032106946430406376626112386597616180496309750246682889213237703904053324871020884361439059488081959596038309673953122127192847751372108835869496935047080700980155074858025604131730063475258404620147236002369891713836171929144668636396303492339282523467745222796007032223634534512766909140442685102584418904570492201684324341894917253032175237239530922296598211034008162517070482977158913750626522651727707806256494681946157783235761890183348879055497450483613801019477368412539258162678385001628640275423241550996434789476999789047034567818129004650602229014394533208061315474592237789315861052149803531837846328248331589659512224483242342277813444253895075523982363085692051676536179446954811737363901900658020022972709523723951884358163778204188129297775705719001490806228818635038403353279131416317452588344363771712213044975538729963867387824904530334029788598822055407151366318620405837106736777248899667424674603112630833056786830954)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1834172783705,8369173125208409307160058983,1022704966155412944319043867007968271161220911485198899040554949726146603782389005979501042796,561646136775523885668700910301060221,21156323096135405480443223673826419332232561582595813334166936452484667971376919064684197009013752160621371287605485521443974,14807021123105827260552659552474862348471164972833677297050990507530878506259193247759409605446622588804231,11692714150597724276022901157377090128332255848873737405642943929500,4736716620163874957330856627724289350817,4646878104967265400450282054610588900517,51297048954964733544243887297336897638395720963950972085115752371040483706365123755,4736716620045032713559460121333972999348,4605853696285183019085683168128169633386769044232451992139185201018716951842195353544496026280734649739222207,305741993521735540893473452034923830467,212692057483891332376265336474334698693,307071221517524085315119916800511417553,4677450348870318467740678905837886708979,6262559056806904245328343351555822906625597335619692973299041145272976757857778,21156323096135405480443223673826419332232561582595813334166936452484667971368514850406609688752932985893472776381038908775924,4646337149809901472025286522787135921653,4764041619420849610216115520148840720198273629447797576819502458498133988035045437391078453221378663374319506955708892386053692927]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 626903214230108393642587269793979049855387507519893614652557478949557835893148813119825434027951166669387078461010711924419017050390589583454587674067727309644007130076559351675483129707356115425692875511134580173642314224114178912982775933135673357470643013375112654952025751265314011437862835965651566681833676563782626796268156367288580606836269807475129074816475010358936252993658954797241932227801952337898175806508730817201872698609674942243981423025754736993344164007097547537701827493472292687590987283333752747302744493148017237313115877179067028918976085545947691169200163505562967399983889533243778257663605018048257550107975190959100810576042050416563936543089107779927414233481900959217768511712802663256701824703238679050317494231151070804820364502768560346456199194249143691674048277688045693307702752606506615415755181399738107173923206426447559254957020366990107674880524713324346106540961306188410262109353955664882596313328833818317006318161749306413287410478484013249975009489804541430717231373090314758367119029633657930444402905947563439233991531603289498072033052573269576078819998142084687404075786422205053510788225013880080202909549550271334401855206900176739498387306771606612000238471829391664677748698136521458945227821010664539396531885545611338801148555884543056197992436403112160676879221854041415057933513339450810083409698060054567860473698356434742855759250572493652061801011480267828149303881274286778107198507079097415974844683013340186763707972330019219978709859108090541421373872415694751056290771732361665507013768652024380861870320212758842728601521505561783918739689061692430420427914799820741435743245891800444221886028416648753576376641869477569441201162236443703252035230553680197381347220941688123772156547531166506751411703166323254424435730369023995885830472078697274846340923725017082090218391782303241712271412339556133900563846590688024927991964322402544458861925493673412981710165258417656515700083978079050769177454332317778254455557607623480776145933093890440824691801728762056777680334153084603003626293762252397095506877355274830366169870787426364346232493028387525936980632179706240200268692611588546571508176764345660108473660938040517982411763938741999470088075340397741988120608403762577706543042725712159480604783408215650837674349694032978346276871669836890616718179893665469710221558860054483096338241638262850582015170100089523005970521946548393396823424932462804864930294599928285598051409658479989813084332053363031042209722516559853143028831976008616720968589507836743215847609257982465755215857099324442118441584301239436498172660627561425888830099125443717102466092476645096778991908541914348980180500659908374176301820044457901358129231763638608089355210453189810101424644692106502034258892027621882526065492910564053014769777667561586478363685430373771675822214289795279374720542682483056730310592)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1431755165197554385502824064674778449013023219317429477374860827,52822442217222052957426637820292938907974002170423063765928699480776759526915218979,2582558971696216489311916952371389078641670115062965494893424859922444820723695660450025596771597055658318556741058535134,4565832383102406774290836889311,38944762048520955705412350458699491,212692057483949362586602356141894442724,123735493478494673723127456586309294717395465827496578118415759495826228769259076918700382272242294941097762539,13609997211006089767500314001567217160038047202532706492141,10750195229504924530900638385899874640948469498,169771786694045369750105389278434753534068485955761668005637,225978901399467791160198382917081767686,11391878473582455595535327835257086728969928447755791577624538291986,1892800640929954556496545514547342207907678172163744097368498572451208416780779015320572764420176977735,15505822850498187726819700855171827367152718247737261319104777706964754823099459788865311973680939289124705,4686347399584424571162648752994808708940576089488528964934242366358240708867878048568766368190210637499792905909532477810578399116,290802779165539732007477025661066077015424212877,2604039642063845013975860317726086196297644551085978,578212478032840907416926284342534070,38390557897395606098046683949291110330570354230111380738068053738946103423285181070644979987090686031644634635128924107161688491532217,314530430299712423315578332242741280696985770089901887583301364510731319065041811536286381187127591645471404643140037296102489721502015419,11419206704401200074876789030168201894081241023,2576346728820447684823100665561546120523301003883545947112137106644904761784090678946998740439691525913322721017782693655849757681450483818452,28204924970242048958104888662199663369972073515090862973964963450105990650728850841279542697956,1416361592760376853666220670548902860613755357196883656988082114931079203270307575484964526479710323764381769331330647385087585730700797947437910098812927]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 447200598489762405431658758331435084323560274645083523952424073208627762671313042265785987857211803702794491364770843199898462463152460470469166475903706621953123393625531605155075341551157186434999723488776738001753238019435145941940065181849952667194796752871447932065971581635862766567320343303005014928877676627196746590776261079137969194043733796107277242555875427529828798689407751825544290960818885897758151774596816162759925943787923049061405685859617000329732417844136518434622063924505981659175035645647758724683048433204983644719843351861036703060038188357947745846231875228409871800506986127038722542994895436330864482906250569993381743479044125709847563691607298529686142923993639504255877154323137764326795295459396367106207757546865629147820173309727957224055605302493008278896388901879067404392236453551281701719514662546573386054428194070557957476190501972973553811174600826572306721921847400985283154770332742746912652345314016170433928853432670189878865624611959081092699639921106604516313409347480892589363537850917971326567505767462967969552139487826132838116781543360819539011948090675593353473945490871285204155998409833105281246026563952507476352668696153143749014417560140475137665907465745931964851752561297871409034429130972608742919674883119834875027667090417940872335909245139096695507550239142945119219155963567124971682841924336112725091815982701837957530417374305102284980949284299806170273916766003750450865337930242372392460155551130184685680684089977244715953851964886864712494843837147458416779466741742499295705674824212995581735709331704846772914547334327513808251567333569591785693714907700173145553476810676018941878326862717864115196755914119472739223569987945496087468620193897299326867379145499712758312267822117084874866436383818919792285977747397051728160035336081221183401543257811865858148515247245327070308898692486891246424858194527299172869294779091828064533573922921650532034535016903269386992228518426070377727790628264633784252600956912232745067633430787088789721735668849567470152337185556366572337801896153432463766517047253967425360378120215810561851943394457850370772704547385849070498487638115576416747773011122557065983266589771165203400480259446492346639821397691691400195080200540957623765862423374687649077294476200527687400260568858912928775468785855926836611946041264609811288731942254086752473251826769816352995795806240969424111931135805188719489572131127041488346438838343525667388489486017164786479169304061045621823664082255486210534839043806958022105269879893457072052065458206773505724590237708967055176585572795186666775795968099732611050926246310897533641208267959311350421057949251320512207569770723775619149078115984479845560675577331312444704810265754017496272719309830895575808930212512587292679518005124262829890870274541825096378107224466488034744)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11692714150597724276022901162827590174174508533703872494143255093270,38390557897395606098046683949291110330570354230111016458005272361549630948284629193691663610608618199425976102038778789713754049323101,38390557897395747343157083780763139072475633216801116286191880310357528667556025894660105179875069635110237480274968557498235176984855,21107879976888700040742553835314021728623056404317294517722407538123070967470869871063262610792205897733416486399255981583061090553222397884997963,414761668779686233697204250404034070162645921496118434472675315480997499928271174869365,38390557897395606112822436272939040035174994267664871634910174587974173448765239220283809274920072178706325947620622155016239545688560,314495450295464805064412517044498210354308704871137519867832839908850666458571163900886188626789288267893383752073463003305628307493593598,292765244743010426843932168869059132827950490111]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 214674071686803693516657610289640358379823044763109089598997917044573655030096108783966143843808515330905302049026773715411819669571352343970687102260641133184645362092648069508135178968960866762873341010795522660850787971075506129878503950288724808931772842148393932090367644279499585428066554357741734397657577056286975245985002579787536754790957545128974186237281573860958432320525242656976359278799220700958343067018592173168620488677206469424618884928776543448839845941779193260054956092284572824294096730554940413242678092879862268161400282326281158830579239007663313731375542993173252068293943259462012791556497388173204617675931940675987078717340634164391898452672037331812235107823704013404900135788524622338853450121393417368167746104753646680921453900542351008539885072282281781897799499519361111728511293678221292869045137196671769703296677172737886237250076526881091981714841999616377730666470757426461868216394454389890670179369825599360100924811957196210652491385357306527081964516799045219247459543296756022751709750770777702622782786741838182477414230091222547709669050207757766748733662699667428241746260643833758367359005215382638662511088761708621205468085496146301316958905664195470850481374200220708385004833126259094132663201320316982786261268546489834404590534371258089525556216755393931357626946457647126050823040709015138823407754082962668466230674974937918911752766175613866442993851054000413809198964200913947727641865718763643697381947548682773489051013057961852359748194454725592511147007781855509357284202780222296687964640709458793806050162635684367209243464383044759477700097433165705141403144939072706717213978084171697700775584366440224434270491166987361633760887647725759711067709926832890624753034401560189870079178821513413842278263269491398408194747752842124046386771731997090909253285692044385138914060385911032971271850208990257810928542744547340139920835535126038902995739389556033097167296188650290290612827210150798427914583574545170870865304250430257814784159741517151093318329036536915376934523778273656343972727979733876955542033759439987587579808812621999905633411565945433224805484730474221555334882671384533493226094104955280729355718869852052623170346692625552577627488248735185487477159397900908201871932313405003528799993113892404830242884081905609483942315509451382228656150853383256319444120307225738648347891889111196877174486329615142429755784301262854142468889104858484045524336787116377301768279645480629500206830978143718282903876521970611209548272801868926764702256078333990380817659296393283027653850419801796282033712934813016390538234775391736448937736066761717956542376085339221993044310863574689685718747163997582370704686500042497482422240227480357954117933242072305596587762321096421)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4686347399584424571162648752994808708940576089488528964934242366386214888968634067488510298247133587570115702384205104883794289334,2967432401262328474184832146917868686910176,4686347399584424571162648752994808708940576089488528964934242366386214888968634056526668166223092680430707035853031286615396426628,38390557897395606086964418584533472943641199328074211555046357097338415549132127038446706241720933195902356397807985452793730263262115,53800502532566296036714046177480009887552159319574575485805792071590205991039647004756436622878868512453910518980196660596566649990977262145972215885587588704715540722197454,3610493452402688116527541018192427015163897209011754098191000499599743173033261806716109484450832978949249208057333454336659723408207883422212464650364557816248266266710974002209791]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6854134626007670039178414080415781587086552169795960582825988984489671831716431150585943355763339726789967231898635267125133878010499463945317266217845939363277720392654552592988505494986979940230536251009212804752563497786819547646622085103672807317341366581261106796808470232376619538765708566232280444563719605777558860085686401057321996482766808880737407678445620693788439842314856307992860717465230469906452417639370901348890950910381378727550127122064742066692697760013352485432812518043838446456025167707972270777258243423265045058975416933558737816849266462047968705069534615862817545631137157745120252040850689612730581237201723645558779824026469041059388783133234040156839526267596320672331795094734928742066838281905132485458382614704820586170194802676802526338772277188421113467242427554042698129424129303648864654903462078436723361271023686318217061326619540004617552029203210309553447453912603332371176392677412362541038002251478514093571174225847927353688947023166600695163055925611707792965377262098148989869343375062527073670702491300284007587586832324308777037423533618163149689186682385315044307471307146934375534730017341415437261962016961969673893443575965765074896417647147963236412721604974620162747034994728658364240894660075026070510305761944474448070223739726862251070781282156824940563111537549294019782404433948791919657408172249249119145562799954742089521715565832323749191095790422164587489924088013888847718799885830218881383124433183185237309436348593376983991020782523954686829212763387108280906766610166851226331326865244709395715512573768260471184646620025109081996772345763747733188384677128664615135156765542545891199611406901571353048117726081183307460485417330885652364712255076266187710963514606308955699572461745670812231260656389661543816511405856038285093504916379132235104930775468036081042719741076564364854935837764832640932880983247500666629904464799925779105005952124567774059827147693363038236518192164042818076808101409910271384510239115764577244839721839273501124695649742239936595379324748659325689024063857462115765705550622264032443339994828273825441740216274964564716732072481073885353167152881694266888901805688902956911652621417136278555207699034502010867928471269136993744053694589747422748870775408639412772149595465160878346057783609588472878083969039180525855164712602841324106852462737306380363320832805792926156419148192544340290271320180183911206164561134483326131930125223537016356210952712323309416981571133050761651361367512455423920105419130424998314892901876271388693924126881682811990810728586908404681929532202857393694252513014021980895145427584894534034883962995151008830883263647862235349463987366644824384529703834872100737749721777303936623449289808221631899229336560438766089605898736641132424143428409060)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [38803245693227757678421519438447135046411347,2582558971696216489311916952371386591964653677835776371556404915835597431031084879933320752530380458452245534746970530920,169746999704830523150423430233218966615772228170542905140332,29856974740725743986883362989515886,49644464257369635466943634448201767394396268328891413538167352167428058023647618160,38803182552382542878616891758654970504029297,7880733741073656191928870004,35977477780797870419805893381491090530608248,4753999269073820604871717430394,165332871425423140381401563550056037429696071814037733745807,291119349327285688964126331931430331549,367552068663488640325878106104172782756,2689760660464478675439293703128309033378985,8615833542823565050775151787,19787138409151207054983714967593072980998935442826044598,2967430405310508553880243159746167185712364,8451637450077722649916712191,37451935252220782390681783303222225108706561,173086936721102476723399191274286866193139825959482280027396,51297048954964720024778444346308055293168917072759223146957876783773464281959474440,29856974723800339592255804840256788,528804429267223776993679060678845717,89102931476829404556008429718274939160201130904382339724438442516522264,25963385847162776283964542435730713,40242836246231324739686424162870554,40242836263157024156074383848744221,165332868438844990510605420813288912488337174114369701782816,212692057483891332671521334645841372449,212692057483891332671521334645841372455,412090499052875746201160808489432298306084176870068228574691556642100755386165983552808,2414407975773923857791895945447753161597960105076011,2604324412426011732029117143752803539099186472199474,2604324412426011732029117143752803539099186472199481,409298423826504549771740623640300089178182944369955624058288049005049017682468869875005,4736724327786591513478630894235364533566,65252272841234244744532410279232,578198365717096877491838188718499137,554506273035526762797588609878533443,306406850997707571493576216103361848644,335649866904975720697459971429529429317,51800976127325169619727629528142504186175370878038581073866423833765748558476191047,52141868038039828499054622508008081386895397712894226894398586961085044812136162634,8451637450077652281172534611,559878120757253355600389289494291799,90329714375532798833456772811540496579766372448647104830755845749974370,5960606439103843599714156565371679958098375234928619716018031157373881498576243,5940704673766179878625730302323311723936094456314212744073749385122521429419380,6343263109005286964277988804892578278582228387378353767492176142025031919183232,570896480361783624690214555511235971,300738741192617592160517623338928032891162174854,3644650234838350151290476471687,244591987919657471765626490882205590921,52808830472047457271561926509578917955789797737937246815362316757736791897666594191,401330853589766517409513097169117085563433668657081216300761058355226613795338294764948,2504645057800341886315318076258040196670882,212692057483930019773488526476635317694,1022704965791199582302539231376778990022524413328397542076351699270938130829910195245460596165,21156323096139013282273776125842106722215660555024000400030945764957968845719953206552843212753789433554088144887493632828899,68633002366374961970578679661059194884604996427383582790582145345632186227085993589104659526699820542,20048234580801753805525982087892633498248401314254005759]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3648941437652101728489231988515199155653629928655541802799198755377027340028219480324355973224770695347393002779420448694863980102928839980385105453363291001367358004935553304562001551410643023228081572467639867483208300221866445569144265981354646803148383592009391819197894648686057657194912739813269702043346193528621986459469655683762634900523849823288609821466241935667029879495233943369714700662142258986844675234931952725237736839276690311148028673703912507939826713090969899657227974127378432456465962610441284222504595584877695450049679925055197976544302195417981970799831623840528794904514458880283479592663294283413259748053879130952192015217322502075916161887238448366774658817625520499828543852548406645396403576979570531470109057265381236952981315709480033003361209894367939505169271804202782112132840086826014684103284026136452862835674363666547261938952645328578772785521412882890533299070588167497909428931313959211479298620926433575408225608649540819425899260688799448041273810931943776534676623356253800933964694326516841158552633310482171006419771021969526481255980181574751851886529514931828791368859426698354942478748742779696185404622579574938873270354065206299519512060393180756536606055867409081958618828567243929178223851498251369278322915867682253666753170724645781548179516383473894475708290111823475987955504064916594942846086469799798992521677856628149600159356901557190466677154982835117941857582248386639534958439538663858749944296331180985241906900438710913044501593675255924563620455121276578639800423301995579456627687781964383832473348092464993630383891250285824267210379019032996388684301807086740560177674965531587794703421016701955521771930644848505062876672443363889070619554022151869296328057251596240891553044814407479577643838562378020081217111772780348554762458717163735223204939861246156183624543347995088249018835975899977704590739855447950343248710713688857291281886712245835647936903963126332341372173160781131949070924900508393641020864235797777664791856497812424627008285305628847259990126187789803365009026137452724805669320536841818440101662981063509949737956533949252052701351301723772283998033830270238310228022613886357001057166573802681192528917281228662433822937228404492244660213748949447857923581746187094752252477551698620367754386324741991809237098423890934696302478252458934341608461084113736454865817686897633738808616408262259900805288281124742631625657201628539094104466892998905438769055248734179569621796403314892432138057104809391738473108279993842179320709976968709379359548448913898173198661977886146518294397913642374089680002954926679219177615964003632329996158933354612901124632557681219737348165075377844781119528369155068962539265682712235381244464044215578728850759457857179152485307707097749868951547790758327344545236106487967766117221649323112132890776114352963478235806281436954178037545258837492893926283429371532028038980021080483811120737060649510149343257826200653544371902370589062117007210520800695830843304733803832049882055515541305754361427271766264633040265617218568280103877686898197421008809236636120949462916433529543417614847476)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38803182552382542878616891704591982960977834,93547211872569670890836688254113813581181820348332,766338759793916995195297587308010089597206027119503277,40242836246230734317731287641008051,2967424424514961720571480360585925724612532,428481767844603364573961826257835034671670894256900810000276521878869082424188153735107,401223694936985865409223056328426065534167798117420031972763549211689667226405976516548,575849358922219207896814561012406048611662798037686567107262423738067405166646554086952849704717980074331221853644970984056773,368943271385558073057535074504459185127208508185813821893334626793844570745885449054508451409861163423300591661901201921257088966,48325360776777886686374989656766992441764458951270384978919991983556656454000814023,25077355767040666634758490947385819687010805748837883348687497306835746025685749252546404496412521244990350016337801104547299057358448584,370974035321681716753515358330735857761561367371880093798977067892927545336563397508883432664331968778352391865242073677967763401,5980508204441507320802582828420048192260656013543026687962312929625241567733706,373681720569846575014822403432438087940698512953301789673166989358371511457467328781383407670293042585088125469696569353581995979,379774012378217506102763254911268105843757090511500605390094312655620435229501174144508351433705458650243526079719184623714019276,52808830472046769773175658196303388233843072757523987866147231335616519248143296461,427146182979388924443371630643400568782593490983956084827545236203229073540169347475406,570245987636660044781246197727506381517697898010644931449395490788051824206099027792270193169011597068786366033521630995654607,570245987636659894419476933418418080312280002005825092826594800915541351969774717853215379190315057696798643405461958546270163,38268560430854290268851036475913674046817876184528643362287326077748140075715743561254776871771275304449503625758030153493839112939478,48325360776777886689666200055515697733276773105527961378744385664016328742460827607,26558999901363421042933010107810625678273563266221169974731110946116078452891119503440466782168,4763388597509622342585713931877102350993317324785879106143783351987519288845820940423616571322707479935284611981242597000693786585,315253780724635801917958612350022777339435263407687545356006459452587577030161728507485443418073783772943580036966369,306806253586194191758377728102116580094192822244,8692816158533962911802483762933592450502556580772843827764628183877512925018811706151646578945216287386092740081199078,27585315107403574456169878897960935,8523184948485110646554312497808995750748936093254776925611565440100369240675582484221288539322163006601388066733139944,8577362707005153055471196177946693219730920734751666914779994343531207108111391148811983155422629765607497180219811817,11097320100003575532567983523713990320101127571512778487095711868909,165313861892120782899677863737147651651832347309099905558513,4671455130729634320626199496994009537218689923859726092749287675407421156907924790280977059142613434290787079087867062686832502776,35992595757355279197165471778961211963582458,2341312180540010392155246969108659447474172,1038482426398829167847421,294727508881296651702997208988050506171631642623]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 47713030276271934507592781092936647473687388178415601403855510099114499254480619331685683658125689746700499602392452585301554245661889919276643152934710137689871866048948624828064246244006142140722879062002731576133882106479508450971793462615160589159302289789469253002224404570304710789605432846787572968477983536179033034497209821292371438793906995215075095161871952440333931901065308768005861252613106159016220754087239397189702133433466357089685595698246700255499366561803579260609233336560553866508296644782567441633054550187638070703038155419897186212446320062681758701224619386974873499055753565466556667236097600665528624652296864505933487008311402908908685724385835489659197744604245888679578707660961682280787549260110406050725348070454159340679822471719825110227009976062385650270628539143272378459025862239713141053964452049918545677745872506720507652492133235792991145331677323187836498968828847033700310264256124131969651361566761059116575278622925246980236622135151662930712696631812787420475826249237890379291673682943589927103511412457439936603652064428766180343615383814279379700510561901861480221675750333547955688231771940564816762827203220903490420939131531603031417830418048766458144929892617311196797959850279421610588949693054739143652012435543395438208054063344811453293632687027347941287325294713443756273538552714508591116110603401679673407829917135041090349911973237006408230466103734318770362152492796662913654861718062255616069950534974550972219291534076105448781586450890264594966069546086368064345436900334613773633282881675193428018807186415587894079290793761065811910940818885686047222062077828557622071769291349266411854356939144001468523526806975032625416071988563173273725795891699596799053084906675658205971178551464253234542203210848005337633512433052258054865509269576058931497664140850832170026832957385789288960705023755734534859566278691326580218257227293366743542033021790618596193272678200197022010480455722126266985194391531218032719820889780071505531902915865272669603234980169066843333569403015213672689582070018874132872126469874206653550506454435921533547145020123143328936568383435253953696186595608339087709101376202818619315840889721595346384937298270972388150555417720094490174248201952520942696160314427837583768145365492006443497267714186587971145629515549486097689696131163236355327352514799892703979303415788114579911078695436493261775800024885902432219118751182506249357538446578639050785677689660504492217457497871286735216001779612041005023667393738091742391672700754567667949380364006769874553043072449976057563432075847175971991458105282608121502535448005625763838043024303282447777778130902284518644451820954914833356362917265944363008380150568842674799982368338275462040056612661016436699533469656112763130517846499933794043261550885665059147418194368752099781250820847646868634538599139677852223760037722138755102412425599358322528791174176047471677328995909670)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [49644464257369716353365654129405975564061406118012836469531564727419346684636932096,36711272116292281423747021041899271211821057,25963385923326578695254068902144002,32453915548341516769867291525785605,11419337386788046385995905067534283300813940742,68258459492117093481431336375939937671109776264335483805940635759293080327401032549312852626460829007871769380293569521672,126764632968600561673,2415422169053172931736415312792341086496497919436811,25963385923326578695254068902144012,21332309920431256973990345130720683941125291878388377614,3010980567886529650049082850984933853374480,40242836246231619959664596085024804,173312598934710520323588109633663018412622107370175429709303333202833838151978360779394809913964012209972766476276747872275376168,162077213350149110595974664905742448052316297066318015866924,313496047049559585523811511954830411837321171463402775427169335585696948194564329999478288754210207945648044305702762740611144180423567413,35498364860957991758665006235967706695313469,3287321832160192567216048245008667765438411086197322833216484882962128609974868242904229952,11098628148012979026815316525580181339385036751966778609909079582789,1041729053478947349440587,212692057483930019773488526476635514957,8774372737987125451532591378447411288756319431103994148119735810552435716968877201869054486697054343811530320171346011,362234832429248399612668788736179447901,2967424424514961720572660952206643135916127,68470284677428910201674907790455966662165829100009085892112645828362979579964931457821854620364836694313851155953435650144,68478272203624509601623692421759610547684631934289090318233764730446979972274821071314053760556113587177355670331295115361,21156323112147280312951442320136191143138388062319479422977917620249338095720745280199242321212716298961601627352018798618722,559173300159423229946680617738775435165876611668172689770636455674385079208949444577918498176990832732443451319777333189126243,70285929122958786230159727591831157101594334378719578449817434625057980066858292754278515530680784485516267071410177943652,45780708397696411638840840834878470555108194169384765859511296094548332619001578630176196186842380169484205125061511456335973,68942299780097898284686899607258976851563604753742544267280524794795430776147300846382026720673329517450225126516140910694,21156323096139764375476851908297390356364107930062967674760463935092161816126783852034195308980201950615323430028204631500903,559173300159423230020072573450457723537422880317839471876126535327770075168552287616705991800067331722969791200488247206717544,37901382742426360610796712839308590547769853936006812625368728130359722788397758838379202618180935369946582235193480164379070923122793,4594963022458860604392505716986214937235879828860318437096678049228901930674491037525304096396950161711600279503612036640090990698,173312598803537546104189202967353131700378395723738298855380724678918903171816696181954184886537923033823059130488543191610009708,4671455130719544945317017811858434513014934704161996392452528503730722757181408507013195505700520287217283907274062084113092946037,69610105912678228122710717496033493837609606690752555108568785496588357447033572597871538035876998412445151788120435435647,570245987640357590663995449105302298478389365393022330605739953330893737237023345827989266028991959483059928623776730282305672,69610105912678503342544636304614887136117042941185450696367485690323205957694299028616668654053966814671525003202821990537,69610105912678595082489275907475351568952855024663082558967052421568155461247874505531712193446289615413649408230284175502,334986226650931677965757479439770069136,21156323096134954358421533565350724084518847134245397809494717368032092672340905206413054978801805727447083884892323827525781,4762839507845099061735808366450472601774925010179828455627428297785284351385720560984003882910893866317676846428810336392441866391,2414407931161543758995938268316889323717594374580377,290802512384164065991721669342482283170977917082,1742373334908037798454028593028959816231069,8690643474819787183206498418234606109420524985154255073950345687068413558204445629319799170905423898074816235691944095,26558999901363598924912923294956245535052263322680980111097738974492237392198136583948001716393,6142233569285214412989217669242034999835688129416348757413564994111691158562994,28558900526089675536214732529707189,15239647180804524431153788828798837879345965235977290776447004261715929048267953907896,119760488777921113841060297779493587358381425260204872051735510102369340893362454594083723254169708730,37731153473246251002439044118387884813912176912435749273305743591444824095904613855957823274707203372418613750059,2492242766376952024877103367589897386008493865490472182956905515923493469166908316866799237724647733062931452899201637696430063406316005730693,14800302983305781736264443392303292651082491248297144148400323698383755487410251563802533874702045738543501,37137311195652997766739534225135841430504548154630291302887335433176046081081347353247181560787873883786359587145532909306584491993500,304229862569944607762905883134137410220987231880185774914140977891433191577010014178164454093199117066173006933801403277871793702751545793,45615444405498849489102862007870281871709722624763926757086016752381633074601636378276370290484673947366077063108210196589015,25077355767717505072696745639034941998695836707994335365212295989238820737675012447111485920038573692546399351367328158985620090676947423,45615444405498849489102862007870281870217752915534566830619870007941170554300267925884327138163282016686598572070610069989859,3005544026357473582090368649492814261758438,124565059069653366155136156486514209701158161858868113366435735924103514190944168795283890205774063795993422320,14800302983305781736264443392303292651082491248297144148400323698383763463427312907887602723238748824381937,53115255821333761313622702804686521619522918086109867761392818009335430451572501297671761250273745720471330685945174552829466751948078393621549125701814636345806191639767551]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2233615627262760371178202513849750573788346992386014165240167257947003573940667840135231521461694210691755708238586647044797766360747769311271679751793568588601966837778125381247111644467718525878911459176558710057921497073784088521237416467917886153494254626093626212962950886257445978561563590394294080333970049872501718302637437251201619403082522829952605560928083725245831627148830663110174736168957413791656320011914872617812104990215592885021722174710835338591219753591977768770704810895559218173465189755134346493506428584898442606081857466302305920123600276353756658695819557205217242591119362920419572383263990229010143877005428382786284468686615323176146356199582510018481246344162874024308094765553998267431764111828046325104702369089302184674400677041070876899376854492146696458266883141447407041393597345139062162385571665954525941225800163154581817204946924192784644540004044887294063859169429152683267188703109876340629229105624503074329839271207610491776626236705887511026890917190946640899137099433801559560700345966019672529272265872315414211234400165063431655398198081653420600107997999026025939609513442469333844296263996590649461123799273505443807588815486687666663199374502079341601706313995364408360689248616377169328253605505063582809887536375941792929646081963138954494039841540987734760583815463737269514980888353312118406036971950927544889204705657084648935168935846665637698048395056623743568735689447321226521234490032523262196026411313255126106340534014243126055824576481843037224764862349112338168019801621933605373948163563725056874948822749969111309181769260034439815617038980906032920877133469817251626436098131005547182082454604877186489714217800770948605084314830794200869026326761934891827799383058800807007550583012770753664107090913546848888536671776958296516613869801238710501894750840007092721007576404589350861061440525544281814958810758501319783727923567237107412788261735450282382422442609216789724427126289722168794040939926279985069867887061242413408032971521055589371386721410746411706242748386284344365889852237089830622381075398141713743427558830867516085540849449950253849146972061465403698126254163649865390372160075128699307736729808424029055857819756207352489453756317624929478417363001222158743119373312242057387041809521794681268857063450582047780233084535542078944562688016631637469484002521764955211678836351756998315016336497138253441053654144697542380380969659119620170346441832877573491983513843239446429316527925841239587597068377064427194950891502407530457251985151780949890747017684871005285149209350521615011322754261627116399487907268233768633354395206250678238604585132576705846785128492645387445102902847921993396224001675272984043421469061893659926003519201519138794614650931837620938868077300142242510584415688093658145324895453144714209916775833685979493548769158156471016629915513061933860508968712861044104491000225220280907482756624230301719803124306059057891556926243880777072395440128398598363193992821541860033233081979846434206046075061595086810872407967192625155522384410221368510)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [578212478047348017252301833633573556,8589247504806682855256206199,587020282845947372727970219226733119971911628676376606245657493869470512395483313276279331560248879731024355936443784082074488,69691377136633296910143003405177,69691375925493147428529279970170,4412871189519773886319625281885667878232479678345572888907297386386410164336587627916946331437177458501739434514209725093507083132,2582558974101711229718015636037187093226132128125319222275751543407540208622950006579382992868726549071095237056869280637,315253780724629079675995313608413215713193822179618813710065735245334977967831628168601938142094371520950547836414975]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 235986548995162818240179478358213809687729003767412456884310864088378836873185150653956061768260349749616002781839790319765413099223866883357919961843950612839030382016136721416312999948153012201265259794758872349013159730155477475632827497912314493264006648231180413825526097507342332395412726316945519508281175365114788971885122697137934249853166642099493300782257108662777097432827561277188696580457337819281534636852643577677816767536932129338599396448577762614639637600478771816699288380163266653425364309261736114430577067480544267168144202997881385657584557743848618369516648454068719487351272071775847452013671883440377793040187751787681863440785976236144624957003276310190914355644628996512276780543355428606658710089647561363306486276117406812300783040312759920676437034202907173783337396208450721481752035552719816439604031822802859859191324497519706542842453899991593857240394192918556523838810280838238138964171612750373674040143367218447015540397453628362961526939256917983515511051029024571824517559725176159592026105036179180352560419378627769797325475196335065420218476498973614079694631445080559910427114419011850805857998969228875062817000165968522033302640099764350667440156351355243753847198714742263320050419454626430750432098673369863868513778917016075538650825548231171769044837082358249565772795820531571924392112590363519601861782782178940275642397517501363518672377882839625882532155237989518305567788155544153430415121024828801667879594777677733324466884609645736674671156421016484795826482035672800100397543194709018468837062243148715324019018268352900424892971477754189177639453278004539792302683689998555190344488940313986178460555287117437725716283892929359316454378016262644844531869677433634640007096640315467872883520609645644109879475476362205015224625298954867759783287793722750320115724481986527743360911345020209847139299173203201820856728328251261751415842836177092104436437541401847296533684255492391322092762741432577793954257751018373299022338927676466562574870898128095877501046569229537561766981331604675110663751441040026366222091330346438364319041910189781248564262702435803828104158257846594293959449993060026672961194140826324167552642810139869916269216722021765999326764670049122422429575218415467020247305403959345715178386155956869922816680274041417250012122621217763941912106748539293386695200170089528705195552211483969066196455687235197423090111644357490800539575045339785090393663670853942218460705709270803527054375200314536781664079625862060219947122868417979729095715468530241585572401598051123411444398494641734388756386369714227060813490530066570264378131202615909714200910006865370692911746558902388990043738499704342593876706081532246083509729005079018669374417769539185406003510897081467537884215866051977)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [40242836246230734317731287372573711,546200076771914601045440729015686123260280467791319174499103358931093999864064790834858721132438915023665394333341642590891036,69610105912678356558633212940038144043579743607621239716208178920331286752008578265552598991026250333484125955158882495519,37402302197484613936072598212770879769469006890892896992171259700359011299607750266629164097069937757207120198889558575269862367669342,373681720600138107459971895710340734292661391881457549314871862025957784162227368674363202773545396750821501357687176905353178210,557337754239547819174851907013766800869910378631209538658114164528235522657265587669613088685433588572803261487725063587343459,67572549368250258387302342140814294565230892320470801155230111911440645055123139011251391978013538776353712943822285155435,38268560430854421411046045950344978184226922026888086338564384332930619034766317025767393976206185027660472708879469804756127835073650,4671455130719544946519581760405567945749815563614610745421587435054045536578368796101693723915840708225669735240427771160183286912,557355396245250046299562850641685314806348498790020916417603671487380463283049588376899227848281615699112575486708518953790593,8136552762682989819283824416826336540286591151663334730182322811071208095792766105096786051696104771875973029578255494,8244908279723074637117591777101731478250560434657114708519180617932883830664383434278175283897038289888191256551599239,69610105912678209723207660505371904108221271820982810339251025713942428243623108180321316290854832108536544561867979337081,313497422297113219786932584356119355913297702852542624060265477532142094426589044814316477223942713284227367500869311311208676131919211899,4671455130719544944414535235660715335513046899749762862012344103485098393710027878072329063162062641241288854690705635160904281539,4671455130719544944415122395945788375423525141063634542201320115827152725805359252260343848310908229298643488440223186444517223932,2568455396727523135454999576259748134198189149908842246289829471854110213329488264964964824983330335755451413582875566809047275355960946830847]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 21053376450804794205062540951792349285046583654341669963141044253036674431849802766359507355375204184938979903845567280125381433922611019421473451195093310347852708674697893306581389770376618299471804544602243322677192921035729672651451019416562351200107111945474200737503487024743912438497583023218918898061693762967640727973008611626797347316779530126401551107985142230205528218008361628054347246555137651171122771764987118919242936864455062849985008075352000724116763900512901051810065605728572397227284141860428117116508923508376705348613259043613609714113167818501500583664001736387967459564869619480464332702878104799209763158027417393485644927252296385138349451275782917965172122036067623830102454435199570297888349811934382136075117036568521940501525312285317130906813728340725162186229367101648551146411570944531476674828946327577832475789959646718722397505183560240066575850348641076336739186752176315212182365116970006283928520820534829257039759661637432609753034594516564309598827261379146912100264958615251640217665645004077296929782977576367007335044145533892258332275614224822041604080058211098151557094906745868320160065546545038755350538068778933463154997816457847407167078286579708502632901410085883920272178530738993088772583347062269846756442608614643266936864097844309947564350931364700720721162559660608997023044778642259981363103844413479568295815798996325314962274501722830890233415394520766128993513259295271135055677482183141851689741142928714203047628587242612941067087701863444938543243620729656192534078398129504680541694824084433090266891127402597871243380575571914214887752365465634614498162836405684100838375129104336773623658295848782288248461573144346375530055415297948286703069560832468869901544129947809041824328183466791324255546918825191447243276610036417866278796220385202131615461249844069713104626925973058679499578025858459953428233774399988216581732427444195341373238107009758741514289517828132760084274679583046373571915161504281383209907721778904252356490178915392070198105494272087384639160011439422571148332809082686531043154199447154843191111736233447055172796925105514195563202198756396455743212453062909326963823556213746868614404894042184917474283382063583776881802965864286357584519891854515796185267592033031027581745299196122549818066730256882867392305740098897478697649742021573976856400533609213570795731983641624471276910277458849806921571782359513939300261986435449607213660135510867369186769442118529203721801901772259145649569440851843859560222002558875685465777860368256412742677416884213450857590286104896042032037231601068765117216548112864257733947425348676549160300357425021879251202362239373405029584727899965333594748832194676569112895166361763924247298340770028040856305385718065139514572873368401404772128494470067478711514675293009159130967504536041784854833132588885561618970586728126530319384787640309766888221115885284305860648131987327024499465117542987447454018366293121418563796060678861949120864885890655378587188689645543800688410944769741431603622411026444170856695231808437885401427588911279404876697040653242620139382024515732040315921051308721179504102)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [38483127529861948202636146680289537624992312219993251000223094466549978592113839740070062369692049404349579898446]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 79 s15 11776 (Replay.Compact.unpack 79 11776 2622157856181344430008053738846872372150820483982713404259343877736554088298538367736182920604293253639864985113829049097464566348954798857887537650989899567391807170124055567429943211098716824707653180215222043262101581904280928240583171100883236934732076416993216367542407538683393767125871075208721349445368371278604944282864937284820030950374178442233206719838076429175002721218571769341753899025038245733391986202049645861)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119410592241661899874042875720916786534663567902386255685130961816297641345640 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 11854
  rw [show get s16 11854 = 119410592241661899874042875720916786534663567902386255685130961816297641345640 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119410592241661899874042875720916786534663567902386255685130961816297641345640)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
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
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119410592241661899874042875720916786534663567902386255685130961816297641345640 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (119410592241661899874042875720916786534663567902386255685130961816297641345640 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=66 ∨ z.val=99 ∨ z.val=100 ∨ z.val=103 ∨ z.val=120 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=134 ∨ z.val=138 ∨ z.val=155 ∨ z.val=156 ∨ z.val=168 ∨ z.val=173 ∨ z.val=181 ∨ z.val=192 ∨ z.val=227 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b20,b22,b26,b33,b49,b50,b51,b60,b61,b64,b65,b67,b69,b77,b78,b84,b86,b90,b96,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b20 b22 b26 b33 b49 b50 b51 b60 b61 b64 b65 b67 b69 b77 b78 b84 b86 b90 b96 b113 b125 b128
