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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4211067) (leaf 4489617)) (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 466329117457)))) (.fork (.fork (leaf 4407807) (.fork (leaf 16084282273381965851) (leaf 56007327))) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57842559) (leaf 52615184480)) (.fork (leaf 42548682827) (.fork (leaf 1228109365533442170262822191216) (leaf 107211444477955)))) (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 139104396091565) (leaf 792339658304644127970357018656))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 72018749857795))))) :=
  ⟨⟨⟨(monoC true 28 10 (by decide)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 53328528777241) (.fork (leaf 87421576536091) (leaf 56318661))) (.fork (leaf 4391265) (.fork (leaf 113811198713999) (leaf 475457037097))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 55794309) (.fork (leaf 43219853397) (leaf 440421933773)))) (.fork (.fork (leaf 4489677) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (leaf 40133852209157) (.fork (leaf 68725987057693) (leaf 38118957065))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 4399639)))) (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 95119231787051))) (.fork (leaf 123709085524113) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384713) (leaf 139105066770555)) (.fork (leaf 4407763) (.fork (leaf 57731273482311) (leaf 452503003883)))) (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 67627146567755))) (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 1143928535577249675705230409806))))) :=
  ⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4506029)) (.fork (leaf 69827243663423) (.fork (leaf 113812943986823) (leaf 455724622579)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 42817151055) (leaf 123710025097375))) (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 67626072629275))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4243787)) (.fork (leaf 102815008776219) (.fork (leaf 4227393) (leaf 4563499)))) (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 97318390046765))) (.fork (leaf 4374829) (.fork (leaf 51809779796) (leaf 56630687899719))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 11 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 42145980485) (.fork (leaf 53330676293657) (leaf 822053845287203943693542834244)))) (.fork (.fork (leaf 57285435) (.fork (leaf 56367819) (leaf 124801751244899))) (.fork (leaf 62127843418129) (.fork (leaf 476933612333) (leaf 140204578889951))))) :=
  ⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 9 (by decide)),⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96214717030447) (leaf 43756789853)) (.fork (leaf 53926305) (.fork (leaf 52228882915343) (leaf 48453926946)))) (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 4374827))) (.fork (leaf 137996964618299) (.fork (leaf 4424185) (leaf 139105067229307))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086)) (.fork (leaf 4506083) (.fork (leaf 4538769) (leaf 55220799)))) (.fork (.fork (leaf 134702591025205) (.fork (leaf 138003407790235) (leaf 109411004637315))) (.fork (leaf 85216110829595) (.fork (leaf 15940131898786537499) (leaf 871577491081897872010833952800))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44964896879) (leaf 4489613)) (.fork (leaf 4440533) (.fork (leaf 55614063) (leaf 42682916941)))) (.fork (.fork (leaf 53565813) (.fork (leaf 1138976170883397857448144502860) (leaf 4424177))) (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))))) :=
  ⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 2 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (.fork (leaf 130307497500845) (leaf 56548065)))) (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4489697) (leaf 54663675))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 51407077454) (leaf 4473317))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 53330676293661) (.fork (leaf 822053845287203943693542834188) (leaf 16516610251866202171)))) (.fork (.fork (leaf 42686259806) (.fork (leaf 444985893593) (leaf 58203051))) (.fork (leaf 4391295) (.fork (leaf 4276505) (leaf 457201197817))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587981) (leaf 136905641205941)) (.fork (leaf 57662313) (.fork (leaf 4530727) (leaf 140203907735727)))) (.fork (.fork (leaf 464852542219) (.fork (leaf 48051224604) (leaf 990414902064898750246514917392))) (.fork (leaf 137997233119323) (.fork (leaf 140204578660475) (leaf 95115071037453))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 61029808365639) (leaf 50601672770))) (.fork (leaf 53332689936415) (.fork (leaf 4972718) (leaf 53330676293663)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 35737416622125))) (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56187573) (leaf 443643552467)) (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4211071)))) (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (leaf 641) (.fork (leaf 4588017) (leaf 57613155))))) :=
  ⟨⟨⟨(monoC true 19 8 (by decide)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132503030833297) (leaf 53332555767837)) (.fork (leaf 4432411) (.fork (leaf 4374813) (leaf 4456905)))) (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 464449839883) (leaf 29138736029701))) (.fork (leaf 4325697) (.fork (leaf 129207986053219) (leaf 448207512287))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709085556881) (leaf 137997098901619)) (.fork (leaf 52212482138) (.fork (leaf 95117218521101) (leaf 437334549187)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (leaf 124801482776611) (.fork (leaf 4473335) (leaf 58399683))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 11545476112387) (leaf 136901614297269)) (.fork (leaf 655) (.fork (leaf 67623924883483) (leaf 112711552868493)))) (.fork (.fork (leaf 53959077) (.fork (leaf 473577759523) (leaf 56908557))) (.fork (leaf 48856629288) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 4 (by decide)),⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4497955) (leaf 140204713140347)) (.fork (leaf 4243835) (.fork (leaf 4506001) (leaf 593)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 4432411) (leaf 747768374289135386171611070478))) (.fork (leaf 16079778123998781467) (.fork (leaf 458812007165) (leaf 871577492225609516479488393248))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 665) (leaf 35738356211759)) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708)))) (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 35737953558581))) (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709622493385) (leaf 69826572574767)) (.fork (leaf 16516663028425121947) (.fork (leaf 132507057627309) (leaf 56531679)))) (.fork (.fork (leaf 4309265) (.fork (leaf 792339658304644129070137081888) (leaf 54532587))) (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 55401045) (leaf 4309361))) (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))) (.fork (.fork (leaf 5014110) (.fork (leaf 96217938911367) (leaf 54303183))) (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 58186665))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 645) (.fork (leaf 4506061) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 57645927) (.fork (leaf 68725718556749) (leaf 569))) (.fork (leaf 99509627953173) (.fork (leaf 4497955) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464718308107) (leaf 54876693)) (.fork (leaf 4210987) (.fork (leaf 132505178546321) (leaf 137997233119347)))) (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (leaf 124808194449539) (.fork (leaf 134705812644067) (leaf 55253571))))) :=
  ⟨⟨⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40669405231) (leaf 139103322218701)) (.fork (leaf 35736342749201) (.fork (leaf 57088803) (leaf 67627146567723)))) (.fork (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (leaf 87420906365063) (.fork (leaf 443509318355) (leaf 58006419))))) :=
  ⟨⟨⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 53332690018385) (.fork (leaf 639) (leaf 35737953542169)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 4530727) (leaf 123705863954577))) (.fork (leaf 53332555767885) (.fork (leaf 136904298930377) (leaf 136904835801289))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 448073278175)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (leaf 4522491) (.fork (leaf 4358525) (leaf 51944013910))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 822024830477183337389646970892) (.fork (leaf 4342043) (leaf 16228362279233740827)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 461765157637) (leaf 124802288115811))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 445254361817) (leaf 114912858317001))))) :=
  ⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192777) (leaf 58383297)) (.fork (leaf 85214231765019) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (leaf 653) (.fork (leaf 67624193450011) (leaf 53942691))) (.fork (leaf 134705544077493) (.fork (leaf 99513654485013) (leaf 4596271))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (leaf 4456953) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4571537))))) :=
  ⟨⟨⟨(monoC true 23 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452368769771) (leaf 123709890928845)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4210991) (leaf 85218258313243)))) (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (leaf 671) (.fork (leaf 53331750412365) (leaf 473980461859))))) :=
  ⟨⟨⟨(incC true 14 28 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473301) (leaf 455590388467)) (.fork (leaf 5218380) (.fork (leaf 123710025162911) (leaf 53582199)))) (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (leaf 136903762026697) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826438291503) (leaf 16476099295160590435)) (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 4301323))) (.fork (leaf 58384669) (.fork (leaf 4407803) (leaf 4309293))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 13 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4268551) (leaf 4506085)) (.fork (leaf 55433817) (.fork (leaf 24740957888517) (leaf 110510650499207)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 121510062301261) (leaf 4391281))) (.fork (leaf 57269049) (.fork (leaf 4243739) (leaf 16512106102483017787))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 25 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 56351433)) (.fork (leaf 5218911) (.fork (leaf 54335955) (leaf 62128917192781)))) (.fork (.fork (leaf 476799378221) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (leaf 136905641074869) (.fork (leaf 472369652513) (leaf 68725718491165))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 38655893521) (leaf 52228882915351)) (.fork (leaf 132507191861423) (.fork (leaf 48185458718) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 55024167) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408))) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))))) :=
  ⟨⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 61029808365607) (leaf 130307497681093)) (.fork (leaf 452771472107) (.fork (leaf 69825498701855) (leaf 53002939)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290))) (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 460288582399))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001260044443) (leaf 4342113)) (.fork (leaf 62128917192783) (.fork (leaf 475322802985) (leaf 4522493)))) (.fork (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 4424141))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 4473289) (.fork (leaf 16223910910703919227) (leaf 56711925)))) (.fork (.fork (leaf 47245819920) (.fork (leaf 4358465) (leaf 133606032564323))) (.fork (leaf 132505178579089) (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42414448713) (leaf 4243789)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 136903762043081) (leaf 80823165411331)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 56498907))) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429))))) :=
  ⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912858316945) (leaf 4522487)) (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 131403384971311)))) (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 85216110813211) (leaf 16084264681195659291))) (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 871577492225609515379708264480))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 442032743119) (.fork (leaf 1030033819615609698666218192928) (leaf 57826173)))) (.fork (.fork (leaf 39192829977) (.fork (leaf 134702322065461) (leaf 466194883345))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4424081) (leaf 451160662759))))) :=
  ⟨⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95110776053773) (leaf 139105066262651)) (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (leaf 136904298930389) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (.fork (leaf 792339658304644129070137147424) (leaf 4456929)))) (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 51272843340))) (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 41743278143))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 53188935)) (.fork (leaf 4334095) (.fork (leaf 822053845287203942044074016780) (leaf 57252663)))) (.fork (.fork (leaf 120406925860891) (.fork (leaf 119311039013061) (leaf 16512123694669062235))) (.fork (leaf 56335047) (.fork (leaf 5014111) (leaf 54319569))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨(monoC true 20 6 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (leaf 476665144109) (.fork (leaf 54628696190) (leaf 55810695)))) (.fork (.fork (leaf 440556167885) (.fork (leaf 29140078338053) (leaf 139104933028021))) (.fork (leaf 472235418401) (.fork (leaf 51132995575837) (leaf 99513654517813))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 9 (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 4407707)) (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339)))) (.fork (.fork (leaf 58384719) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (leaf 50467438656) (.fork (leaf 128108474425541) (leaf 116008879808643))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 38 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 53328528793617)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 460154348287))) (.fork (leaf 679) (.fork (leaf 96216999387271) (leaf 1143923699357457876775989264462))))) :=
  ⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843434569) (leaf 4571553)) (.fork (leaf 4465183) (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927)))) (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 42951385169))) (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 4555249) (leaf 13745036271621))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342045) (leaf 4424137)) (.fork (leaf 16476112489837125755) (.fork (leaf 56695539) (leaf 29139004497941)))) (.fork (.fork (leaf 4292929) (.fork (leaf 127008962797667) (leaf 54712833))) (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 4391293))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440541) (leaf 53332555735117)) (.fork (leaf 16223858129850556443) (.fork (leaf 1188499817268455151218130681952) (leaf 4456951)))) (.fork (.fork (leaf 478275953455) (.fork (leaf 7147429601283) (leaf 132506789388489))) (.fork (leaf 55974555) (.fork (leaf 43891023967) (leaf 441898509007))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 6 (by decide)),⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57809787) (leaf 78624276406403)) (.fork (leaf 140203773255855) (.fork (leaf 133605898084451) (leaf 451026428647)))) (.fork (.fork (leaf 137996964552763) (.fork (leaf 4473337) (leaf 58384753))) (.fork (leaf 139105067032699) (.fork (leaf 65427989127267) (leaf 50064736314))))) :=
  ⟨⟨⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55237185) (leaf 53332690001999)) (.fork (leaf 35736342749209) (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821)))) (.fork (.fork (leaf 57072417) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (leaf 35738356146207) (.fork (leaf 443375084243) (leaf 62127843434573))))) :=
  ⟨⟨⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 7 (by decide)),⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),⟨(incC true 8 16 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57990033) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))) (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (leaf 5218508) (.fork (leaf 140202833862863) (leaf 4489713))) (.fork (leaf 4243741) (.fork (leaf 61029808201775) (leaf 4538849))))) :=
  ⟨⟨⟨(monoC true 29 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709085556937) (leaf 4358445)) (.fork (leaf 454113813233) (.fork (leaf 42334217674757) (leaf 1178586625400023222798062420060)))) (.fork (.fork (leaf 822053844696854088489839919116) (.fork (leaf 62126769446957) (leaf 136903762043093))) (.fork (leaf 461630923525) (.fork (leaf 673482905652448238364382052364) (leaf 445120127705))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 20 41 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750395921) (leaf 58219437)) (.fork (leaf 140204578889967) (.fork (leaf 96211495673871) (leaf 457335431929)))) (.fork (.fork (leaf 649) (.fork (leaf 139104664461493) (leaf 577))) (.fork (leaf 4563499) (.fork (leaf 4407755) (leaf 4522395))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56875785) (leaf 46734412161093)) (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553)))) (.fork (.fork (leaf 4358443) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (leaf 58384737) (.fork (leaf 138005018534011) (leaf 97318389293101))))) :=
  ⟨⟨⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 47 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125908377215173) (leaf 35736342732825)) (.fork (leaf 88521357615247) (.fork (leaf 62125695688749) (leaf 4366867)))) (.fork (.fork (leaf 58039191) (.fork (leaf 643) (leaf 53762445))) (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 57629541))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 11 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332555702301) (leaf 4506057)) (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 47380054034)))) (.fork (.fork (leaf 4374849) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 132506252353737) (leaf 137997098901595))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384705) (leaf 1158785629363652716749034913876)) (.fork (leaf 62129454243913) (.fork (leaf 135805726941411) (leaf 633)))) (.fork (.fork (leaf 437468783299) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (leaf 89619258433539) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))))) :=
  ⟨⟨⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057823917) (leaf 56515293)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 7129)))) (.fork (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 85218258296859) (leaf 16079760531812474907))) (.fork (leaf 458677773053) (.fork (leaf 871577492225609516479219892256) (leaf 657))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(limitC h true)⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨(incC true 18 37 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 980510172086854270676569718796) (leaf 473711993635))) (.fork (leaf 585) (.fork (leaf 138003542139035) (leaf 109410601984131)))) (.fork (.fork (leaf 56924943) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (leaf 140204577906811) (.fork (leaf 4555257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4489617)) (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 466329117457)))) (.fork (.fork (leaf 4407807) (.fork (leaf 16084282273381965851) (leaf 56007327))) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 57842559) (leaf 52615184480)) (.fork (leaf 42548682827) (.fork (leaf 1228109365533442170262822191216) (leaf 107211444477955)))) (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 139104396091565) (leaf 792339658304644127970357018656))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 72018749857795)))))) (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 53328528777241) (.fork (leaf 87421576536091) (leaf 56318661))) (.fork (leaf 4391265) (.fork (leaf 113811198713999) (leaf 475457037097))))) (.fork (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 55794309) (.fork (leaf 43219853397) (leaf 440421933773)))) (.fork (.fork (leaf 4489677) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (leaf 40133852209157) (.fork (leaf 68725987057693) (leaf 38118957065))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 4399639)))) (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 95119231787051))) (.fork (leaf 123709085524113) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 58384713) (leaf 139105066770555)) (.fork (leaf 4407763) (.fork (leaf 57731273482311) (leaf 452503003883)))) (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 67627146567755))) (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 1143928535577249675705230409806)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 4506029)) (.fork (leaf 69827243663423) (.fork (leaf 113812943986823) (leaf 455724622579)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 42817151055) (leaf 123710025097375))) (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4243787)) (.fork (leaf 102815008776219) (.fork (leaf 4227393) (leaf 4563499)))) (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 97318390046765))) (.fork (leaf 4374829) (.fork (leaf 51809779796) (leaf 56630687899719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 42145980485) (.fork (leaf 53330676293657) (leaf 822053845287203943693542834244)))) (.fork (.fork (leaf 57285435) (.fork (leaf 56367819) (leaf 124801751244899))) (.fork (leaf 62127843418129) (.fork (leaf 476933612333) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 43756789853)) (.fork (leaf 53926305) (.fork (leaf 52228882915343) (leaf 48453926946)))) (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 4374827))) (.fork (leaf 137996964618299) (.fork (leaf 4424185) (leaf 139105067229307)))))) (.fork (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086)) (.fork (leaf 4506083) (.fork (leaf 4538769) (leaf 55220799)))) (.fork (.fork (leaf 134702591025205) (.fork (leaf 138003407790235) (leaf 109411004637315))) (.fork (leaf 85216110829595) (.fork (leaf 15940131898786537499) (leaf 871577491081897872010833952800))))) (.fork (.fork (.fork (leaf 44964896879) (leaf 4489613)) (.fork (leaf 4440533) (.fork (leaf 55614063) (leaf 42682916941)))) (.fork (.fork (leaf 53565813) (.fork (leaf 1138976170883397857448144502860) (leaf 4424177))) (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (.fork (leaf 130307497500845) (leaf 56548065)))) (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4489697) (leaf 54663675))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 51407077454) (leaf 4473317))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 53330676293661) (.fork (leaf 822053845287203943693542834188) (leaf 16516610251866202171)))) (.fork (.fork (leaf 42686259806) (.fork (leaf 444985893593) (leaf 58203051))) (.fork (leaf 4391295) (.fork (leaf 4276505) (leaf 457201197817)))))) (.fork (.fork (.fork (.fork (leaf 4587981) (leaf 136905641205941)) (.fork (leaf 57662313) (.fork (leaf 4530727) (leaf 140203907735727)))) (.fork (.fork (leaf 464852542219) (.fork (leaf 48051224604) (leaf 990414902064898750246514917392))) (.fork (leaf 137997233119323) (.fork (leaf 140204578660475) (leaf 95115071037453))))) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 61029808365639) (leaf 50601672770))) (.fork (leaf 53332689936415) (.fork (leaf 4972718) (leaf 53330676293663)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 35737416622125))) (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56187573) (leaf 443643552467)) (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4211071)))) (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (leaf 641) (.fork (leaf 4588017) (leaf 57613155))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 53332555767837)) (.fork (leaf 4432411) (.fork (leaf 4374813) (leaf 4456905)))) (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 464449839883) (leaf 29138736029701))) (.fork (leaf 4325697) (.fork (leaf 129207986053219) (leaf 448207512287)))))) (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 137997098901619)) (.fork (leaf 52212482138) (.fork (leaf 95117218521101) (leaf 437334549187)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (leaf 124801482776611) (.fork (leaf 4473335) (leaf 58399683))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 136901614297269)) (.fork (leaf 655) (.fork (leaf 67623924883483) (leaf 112711552868493)))) (.fork (.fork (leaf 53959077) (.fork (leaf 473577759523) (leaf 56908557))) (.fork (leaf 48856629288) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 140204713140347)) (.fork (leaf 4243835) (.fork (leaf 4506001) (leaf 593)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 4432411) (leaf 747768374289135386171611070478))) (.fork (leaf 16079778123998781467) (.fork (leaf 458812007165) (leaf 871577492225609516479488393248))))) (.fork (.fork (.fork (leaf 665) (leaf 35738356211759)) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708)))) (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 35737953558581))) (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))))) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 69826572574767)) (.fork (leaf 16516663028425121947) (.fork (leaf 132507057627309) (leaf 56531679)))) (.fork (.fork (leaf 4309265) (.fork (leaf 792339658304644129070137081888) (leaf 54532587))) (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 55401045) (leaf 4309361))) (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))) (.fork (.fork (leaf 5014110) (.fork (leaf 96217938911367) (leaf 54303183))) (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 58186665)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 645) (.fork (leaf 4506061) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 57645927) (.fork (leaf 68725718556749) (leaf 569))) (.fork (leaf 99509627953173) (.fork (leaf 4497955) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 464718308107) (leaf 54876693)) (.fork (leaf 4210987) (.fork (leaf 132505178546321) (leaf 137997233119347)))) (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (leaf 124808194449539) (.fork (leaf 134705812644067) (leaf 55253571)))))) (.fork (.fork (.fork (.fork (leaf 40669405231) (leaf 139103322218701)) (.fork (leaf 35736342749201) (.fork (leaf 57088803) (leaf 67627146567723)))) (.fork (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (leaf 87420906365063) (.fork (leaf 443509318355) (leaf 58006419))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 53332690018385) (.fork (leaf 639) (leaf 35737953542169)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 4530727) (leaf 123705863954577))) (.fork (leaf 53332555767885) (.fork (leaf 136904298930377) (leaf 136904835801289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 448073278175)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (leaf 4522491) (.fork (leaf 4358525) (leaf 51944013910))))) (.fork (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 822024830477183337389646970892) (.fork (leaf 4342043) (leaf 16228362279233740827)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 461765157637) (leaf 124802288115811))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 445254361817) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 58383297)) (.fork (leaf 85214231765019) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (leaf 653) (.fork (leaf 67624193450011) (leaf 53942691))) (.fork (leaf 134705544077493) (.fork (leaf 99513654485013) (leaf 4596271))))) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (leaf 4456953) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4571537)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 452368769771) (leaf 123709890928845)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4210991) (leaf 85218258313243)))) (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (leaf 671) (.fork (leaf 53331750412365) (leaf 473980461859))))) (.fork (.fork (.fork (leaf 4473301) (leaf 455590388467)) (.fork (leaf 5218380) (.fork (leaf 123710025162911) (leaf 53582199)))) (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (leaf 136903762026697) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 16476099295160590435)) (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 4301323))) (.fork (leaf 58384669) (.fork (leaf 4407803) (leaf 4309293))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4506085)) (.fork (leaf 55433817) (.fork (leaf 24740957888517) (leaf 110510650499207)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 121510062301261) (leaf 4391281))) (.fork (leaf 57269049) (.fork (leaf 4243739) (leaf 16512106102483017787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 56351433)) (.fork (leaf 5218911) (.fork (leaf 54335955) (leaf 62128917192781)))) (.fork (.fork (leaf 476799378221) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (leaf 136905641074869) (.fork (leaf 472369652513) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 38655893521) (leaf 52228882915351)) (.fork (leaf 132507191861423) (.fork (leaf 48185458718) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 55024167) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408))) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 130307497681093)) (.fork (leaf 452771472107) (.fork (leaf 69825498701855) (leaf 53002939)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290))) (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 460288582399))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 4342113)) (.fork (leaf 62128917192783) (.fork (leaf 475322802985) (leaf 4522493)))) (.fork (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 4424141)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 4473289) (.fork (leaf 16223910910703919227) (leaf 56711925)))) (.fork (.fork (leaf 47245819920) (.fork (leaf 4358465) (leaf 133606032564323))) (.fork (leaf 132505178579089) (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 42414448713) (leaf 4243789)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 136903762043081) (leaf 80823165411331)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 56498907))) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429)))))) (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 4522487)) (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 131403384971311)))) (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 85216110813211) (leaf 16084264681195659291))) (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 442032743119) (.fork (leaf 1030033819615609698666218192928) (leaf 57826173)))) (.fork (.fork (leaf 39192829977) (.fork (leaf 134702322065461) (leaf 466194883345))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4424081) (leaf 451160662759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95110776053773) (leaf 139105066262651)) (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (leaf 136904298930389) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (.fork (leaf 792339658304644129070137147424) (leaf 4456929)))) (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 51272843340))) (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 41743278143)))))) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 53188935)) (.fork (leaf 4334095) (.fork (leaf 822053845287203942044074016780) (leaf 57252663)))) (.fork (.fork (leaf 120406925860891) (.fork (leaf 119311039013061) (leaf 16512123694669062235))) (.fork (leaf 56335047) (.fork (leaf 5014111) (leaf 54319569))))) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (leaf 476665144109) (.fork (leaf 54628696190) (leaf 55810695)))) (.fork (.fork (leaf 440556167885) (.fork (leaf 29140078338053) (leaf 139104933028021))) (.fork (leaf 472235418401) (.fork (leaf 51132995575837) (leaf 99513654517813))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 4407707)) (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339)))) (.fork (.fork (leaf 58384719) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (leaf 50467438656) (.fork (leaf 128108474425541) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 53328528793617)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 460154348287))) (.fork (leaf 679) (.fork (leaf 96216999387271) (leaf 1143923699357457876775989264462)))))) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 4571553)) (.fork (leaf 4465183) (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927)))) (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 42951385169))) (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 4555249) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 4342045) (leaf 4424137)) (.fork (leaf 16476112489837125755) (.fork (leaf 56695539) (leaf 29139004497941)))) (.fork (.fork (leaf 4292929) (.fork (leaf 127008962797667) (leaf 54712833))) (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 4391293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 53332555735117)) (.fork (leaf 16223858129850556443) (.fork (leaf 1188499817268455151218130681952) (leaf 4456951)))) (.fork (.fork (leaf 478275953455) (.fork (leaf 7147429601283) (leaf 132506789388489))) (.fork (leaf 55974555) (.fork (leaf 43891023967) (leaf 441898509007))))) (.fork (.fork (.fork (leaf 57809787) (leaf 78624276406403)) (.fork (leaf 140203773255855) (.fork (leaf 133605898084451) (leaf 451026428647)))) (.fork (.fork (leaf 137996964552763) (.fork (leaf 4473337) (leaf 58384753))) (.fork (leaf 139105067032699) (.fork (leaf 65427989127267) (leaf 50064736314)))))) (.fork (.fork (.fork (.fork (leaf 55237185) (leaf 53332690001999)) (.fork (leaf 35736342749209) (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821)))) (.fork (.fork (leaf 57072417) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (leaf 35738356146207) (.fork (leaf 443375084243) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 57990033) (.fork (leaf 4489645) (leaf 1257824460501553204927940493436))) (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (leaf 5218508) (.fork (leaf 140202833862863) (leaf 4489713))) (.fork (leaf 4243741) (.fork (leaf 61029808201775) (leaf 4538849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 4358445)) (.fork (leaf 454113813233) (.fork (leaf 42334217674757) (leaf 1178586625400023222798062420060)))) (.fork (.fork (leaf 822053844696854088489839919116) (.fork (leaf 62126769446957) (leaf 136903762043093))) (.fork (leaf 461630923525) (.fork (leaf 673482905652448238364382052364) (leaf 445120127705))))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 58219437)) (.fork (leaf 140204578889967) (.fork (leaf 96211495673871) (leaf 457335431929)))) (.fork (.fork (leaf 649) (.fork (leaf 139104664461493) (leaf 577))) (.fork (leaf 4563499) (.fork (leaf 4407755) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 56875785) (leaf 46734412161093)) (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553)))) (.fork (.fork (leaf 4358443) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (leaf 58384737) (.fork (leaf 138005018534011) (leaf 97318389293101))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 35736342732825)) (.fork (leaf 88521357615247) (.fork (leaf 62125695688749) (leaf 4366867)))) (.fork (.fork (leaf 58039191) (.fork (leaf 643) (leaf 53762445))) (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 57629541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 4506057)) (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 47380054034)))) (.fork (.fork (leaf 4374849) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 132506252353737) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 58384705) (leaf 1158785629363652716749034913876)) (.fork (leaf 62129454243913) (.fork (leaf 135805726941411) (leaf 633)))) (.fork (.fork (leaf 437468783299) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (leaf 89619258433539) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 56515293)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 7129)))) (.fork (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 85218258296859) (leaf 16079760531812474907))) (.fork (leaf 458677773053) (.fork (leaf 871577492225609516479219892256) (leaf 657))))) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 980510172086854270676569718796) (leaf 473711993635))) (.fork (leaf 585) (.fork (leaf 138003542139035) (leaf 109410601984131)))) (.fork (.fork (leaf 56924943) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (leaf 140204577906811) (.fork (leaf 4555257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451737702101558333454,120139825651574157971472,984185451792022408108281874,120139825651606370488340,868114404279976009485094935,3961659608259595000986059673644,127596536630518583347,8451416384296620163173814326,8451416384296690531917991992,4586521565243456971681755225444324577368,122368679916897112170,3922040688347417082706274947179,36775956588,38923702381,41071448174,43219193967,51273240688,52884050033,53957922930,54494859379,55568732276,56105668725,56642605174,57179541623,58253414520,59327287417,59864223866,60401160315,62548906108,64159715453,64696651902,66307461247,170744811648,64987767122505624289470203400321,65205646987271490447110798676098,1901354979460,1907260625029,69233787912823995723732744212632,127989809984170758298,70363060031578063471875343061156,15624128417435827,15575371702440116,1038482444534174224814263,303476245283290184458277123,536111751634637981537409972668829963,1761687081228,122688147726,146312696079,125911208208,170726461713,150605435154,145238757653,146312433942,162678575383,54766539032,35846829956394706189898895317700298533867804,118260847290719539486,121467608145554379044,121503834853592469798,244597424051107799771622916636940865844,252573684006177816238196290913606439240,8153984033592630577723019595,38067121897598018521905897207672277835813221,148461097371,146850484636,91719977986751634469926901208583196203020626432419,227086119396426811390888049851883537073957956595371182210707027919043957985718,1840079802807,959924146214113622600290745,7986184332011929575622807994,8119166172169538784840487359,89162127092199144606650601701643293897115918668226,15324652449206726,1797660381641,1803565961674,15320253865824715,37808897559263344393583656522289615,1031704150026294503215570,69236481321630906087779769586133,1798198038999,1798735696349,311057201673539447808240220712296157663,148997968352,126769088193474859490,122729011869162672611,1846523040228,1852427899366,121503641340619854311,1834710438376,15126698479161835,15478992077165038,1028742545615871454319089,1025495918658898573234674,1022249291701925692150259,15223485031092724,14634074856264181,14682453367886326,337644682622688423273093138116352283127,121467801659600867832,15474204284391929,15421421283807738,15623744308810237,125940452402005905919]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5873707250557288172719968748578024670688333706782476148467673419901754927202760389866052601048203318634217058630780052631943196364452709501021079550964631360265216551047535932888835808142654475251878389770120027439659593087797362021984491166080456131489325882214378875143846934824068566925584586391819075042913175980293816278422496587674847249930545879471052974883341827875009701680218543913914854460871690978196961641682167874480149947579168290478425740109107041085149639784987719212155221332805619691661082674535435696318938852447732477413379825078776856054168949927151513973270206115754743956680824767091095862153399475867323626609665788181831046016013303903503995970434286058210255061418583417869154967698497857446628588551289053841143950155999101712129985043970880959181432257685448251843225373457205099936676456097435773239369004986404891758464907102739076282812414919832011363066912972435186009328526986734735230969420881255157890188344013526222825660777205634030014387870819208494713636877729387957057969896610133754732193345515152634538966689865037890714218360559479426950857053079243485295046034121315622868167853484172038444265869035635783148729403236925716354887580890100803987900379378344728425522061225881264250147101774365331982764716354876621683831622118213508417219250303117547667214645398633202658145919662844402769183168450683636776220747065500105435877466399189635567951971366808532966135472588256510219848904989725164143861960648799811214105106370664453543816474141076395097625086907756129638466309714293874585943078283469824564101292173359329091398526153515553509716788991953545265636070776082275858395859782775907052966022779181391919120094054043995916369063140381054309841440239909553993123399024761205814401658583168973907880661226360470232840324833499400293857903697120831515600166488573181118452687745828260601553134407954846258619542224997359507442715088555597980714302708085853318511893333355758383277223659645586298959663894157854747597896865349969661736297643321876023694408506522897041656771276977079103217567137633498839451377295342525155092845695704678065233951442573214304866514756148585552556392811050703290349493685621228607671531203094560953115562513525934083135048668096971754689141601684677088611888194860418453809880411316282693561004996901671939852715856622545821238088008168924801116565105345795283558757732054579004211578984571781820165977155328026374904556749574520235335277892139148106464741645966771945207751808362574409162422914860309769232426948841936781760799397274035697590038778813879537845869418688004312825945242197046933892751516996884908156434107777388408579437538833018001817612314227920706841889013116112613483041497656587594722109763065014757706710798633569654037882667661631105373586715990659704116527970425259807042905195048888282946087159847918127807749223998183897519510890345458265536449160069052210938691842956779527642048069790935880429498177265338165174482327680570062347585430814430951574304521920934726087599100029194022189055679469395293512553562324311331591586317579733496647896853260815731659323052859166645598490034133617030421249031200304548905677174388580049443492224077265093602253908200458507049203910530126859732636875493194)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [148459786752,123125328636371276289,119089606531404501509,126764729727234609670,4721985020816235739213540194724495856140,3268289863133344097525284803085,70581075010332554258768285504018,147386044959,3693336544184603169,4615343940339763719919879950882,3486193907448872446047302980139,122296565148254540335,127161046494980149809,129132433972,8398524109233535368553402933,8371927150906203168004215353,128386126751916298829,8451413137669663190292730448,125911339602,1041729071504341245629017,121503834854666343003,126764681347112178268,123918058929422537310,4971874301383395579727426818655,124314230557874655840,8451413137669733559036908129,127161042247548441187,20402606706,1870148244083,41945271053836209382297112546185845,70581075010332608579074835452539,15623750214062718,120674974606304744072,69235813991036703948119510979213,4736615763168766612058005986942802563728,4391827956366858866049715620698677940882,14730843690865299,135576195732,69235815202176403069772645077654,147387617957,121900248380509000359,54762345128,329669314667782337754436636782372491949,334986226591506927531424716490396046000,46710264497,148457951922,1038482426519775446143680,36997412994932236559293698757726920,1798197318345,1785849221834,142011306699,1845984662243,1038482372476579113145060,1845986104037,1857798705894,220668398865741642719013741211863618280,730416145139295398599856786899428540779917382645846766,1031694024579704590013170,1393956765705762571727413052665206011335417,35977519652940279118522797627867062012580609,212692057483966287548131021742082003716,532374232392669761392716737023152901,8451637450077511537241461513,14836409692427018,128386078372599272212,547384156441394480949472743385010988,37545498928948798331424712929986926467978034,6099014170770407037699248777100269079316802237246117415093971600613900334240566,15276268031677241,6242849656619801826059110841330722108900053548280669512075192228480647698682685,6121629813199486433975059966399751955366161533083827046596385070222363641090879,4575714142308998702820921643854,25963385847162481027968570221171536,6140626952840067545429594599837766296201571137985331992795651669866744115204948,123918058931033346902,4912455596463784758257938600791,303472702211391326654403420,303467979844908465599124321,69235813991036703948121926898530,8451637449356935600889205603,29857420400348812579478538015904612,37970849813664483375029323816407910,38620193939783666787487944146785129,212692057483891332819095287234980483946,3961659608259324778411347678060,4912437462133768681051288769389,4516285764802221305012859179886,321692972949234104031969997296585806703,2693854246634682870958395888497,3644650234838908665829292249970,3248480404358026903089244672883,3486193907448908483640414966644,3486193907448872446047302980469,3644650234838872628229737812854,3644650234838908665822849799031,3307908780684086572791647114104,3486193907448908483642562450297,3486156430305742534773857850234,2773092081736095763897082581883,3486193907448908474844321944444,4516285765982939033117443494781,4516266421989107470946063881086,4753961791930654664802058638207,4753999269073784576075503768448,4753999269073820604872522732417,3961659608259595000986596545410,3961659608259595000986596676483,3961659605898141536976525071236,198068764628744099781425390340964422533,4120135278462438794664872776582,4575694797429831507103957062535,4753999269073820613670764811144,4912455596463820795857493037961,4912455596463820787054957564810,4912455596463820795857494086539,4912455596463820795851050587020,29856974738307892383682901658997645,1355837163944598288945404687440527431439247,28558900489821458297975682028311440,1367954215628293306848358864592994739488123484989821849,8451637450077511537240413085,65879098457900933462947669316510,14735242274247583,1810011362208,1810548298657,1834173502370,1881960846243,1894310384548,44785719597174923942692205560664997,44461379309302662587322272380752806,44786076203709068153779755927016359,42999599746691952033254819246707624,4736716620114328340358944851130610750377,342953480047288922475410613373931754410,352258076017783333585737262795894166443,578212002633638396551788109022761900,38803245693227757678421519636638503999542189,2918428407213271075427887035313955492238254,4736724327786593931330864671223300690863,356253467677403672176368504069425140656,146312958897,4331965884616523138721411773764789703604,139865723829,139865789366,346276550036751212157670131024632615864,42269433000960491897992718200411066,42269789607494636109080268566762428,138791064509,343625801717446971383782336996761867199,145238627264,145238889409,43893650181148394655126076870431683,359576944572955039761373216648038552517,150605960134,142549750727,2891205817859595998350817066719414035321801,43080907650892724086363831092515787,144160363468,356910374003030539140900587506875372494,43567685481380364176538565123380176,147387552721,148459918290,44867027501375695995801217406473172,44867086978116139380684467528078294,148998230999,45029286778204909359192795416761305,140937827290,142014452699,42918648374063510722972253082227677,36723439874639479528638573882242536914818014,125539552712201343968,126332283006326477793,69235813992955435547764557419492,2496253717708709410742713279189512689942129306342374,123125328637445149672,302800885030518285453318558890430754346619900907,4571900057289818050750850008240311964653,127989809983096886254,8615846824533484254498001903,123125280256248845297,301819652241782613457116206974009190088104285173,301819652241782937975669865400735973245198603257,4542657041382540230140409335880746472443,4542657041382547483695327023655794906109,37202904377718518793743188051436526044124159]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1393944639292455222829875831407459996303462266386194944240634696410095906948523577160669322953477966955886898228602444804721161178879655898599396800405793286306198947633462432055494287417501835417555182428791853249239907285417680124399058199012881304459196609771257708489904032737637435622223694911089668170614079679723182812734382084671932673996409525517085829252341644121838419602488403580619491882280795316382370201797478272495728789732802213044840273611599913567905611553964795091062328413694106502768773863071892751300185333495993506598318674415881393030267509370809448447396069048901335496821258756950636387983486059368519526252006745785768570834082222501118060947513738817442060801267301643313756879890289195725193762672800197248525347126735825715003245153628965970000922018642649664319054134763114117256427609334227811126271757935341886344966699879710859939179351460043177405599166077676027597779760353653107062340230648910769107250703490409450280164763415508683413580651133376177416549935470182574949075143667669236153151071150819278136328374262724360324630405536926244870549527238700096147645649204085722335835219133639437099628179419255376099550268840882264745119758844467932422357766699378906061346067773834634899348994941183753472629654758598408504971176105586323214030890071604308033463801196089506358391221935258141682361822657107169621805013795843171053389555209071266478704530455889646293242483803769574226510423917264953199993550011863992444918339056325782768187688624778070716988375318065128648843174886477435740415646008397640429254739811502531228157408821325682513335175280923293689415868825763068060878181325179400593080929920390118107005425637177818286680900528412243751764552796694843615942157469703320915710927249671734060114912338215281342895478473280092747723203193136722769149083555137231634545470513226373992422197935310357773367047179974198536232914534002857361702459117731660618268054764342101892221734768847611452686709142793085607745340815737235194156072154003108763062894425640581802456773795421319091738650179773296197160228399634969229446676064366731710079595981495770176488008457205636588400595420770696301747546711554017170917277939705618992292770767433751384386299171384077012060663606781848730262985332190706469135137340024947727334464901277162976406315965311853827733698849308043673472465241104308447181526664138447539881993190157118874792066646525796729446179325301749125896080952615023191375656208540313441012383959378054049380140785156209616189356936260559716471455579704073844973478760087452220796310047281739358547165177650751392908745141684531246590949736959893640421145726716831135506991919880985894886422960732319993602814220773572042598484478902336716177459736361578455012638307260105982732431575080409618237300457414182479734924327807466378080211767539683133348612776768160763313278300041542778161863855226066675097062086751699157943705465936600779901158829216224315096587049872124204540562535081118355976534220468101820666159663676594783465346703399383850585298230861911375227522986529836017929188242867686748631240883491402341512256155263095781772820964250067574500676250105530390218411182554067004610135742847353659167497816273032517432272905064097553120991971370475473873427392588948306699822748770374258341261058798685437936031484057517983447725959238894752437890737335797836402289092739524535807700651560469232053010651923410973167158717349357882806419313749998733158895107507582867960710029853877821883469727987847072646425859737982851061802531581208991420842386875599733569850235481063541389454046675430312829097693376763559634168704415431285546950950581164669869491931720646449324714582293718222527087010166324719302390618363476272223103480734041999451339668061906814361860047934)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [304763350607989629386302140837575629668492973056,125539504332078912517,4586521565243464228630873813984763253768,125539552713275216906,4601143073207005451210001295472451392525,4586521565253371375722615702271308928016,127989761602974454803,119053577583770801175,119089610778836276249,35977481770104490161776920918995731172398106,7991968198422224904444122140,543245722782470828136485242307449887,120711007801370219554,120674974607915553828,36467496354649912642805484809692501476742183,8100778310805555430850565162,362234426820674038155536112635136316466,364892882812243869901343726755697005620,367551338803813701647151340876257694774,44461062378515766234219331624277048,38620203875944978200125131056845885,212692057483891333704593056964489417790,212692057483891333704539002773038961727,212692057483891332819095287234980484160,26773998937976510772478590708945986,40729594281769217737377141439009859,40242836263157023957909402906170437,3005544026357473576047363135114132470993991,3049100169323353699370675084865398802060361,2967432401262328468139465179081774431310924,2891153977561923934575001999939566485967954,2923821084786334027067485962253016234267733,1366734175297402195261932015607700364072023,89161948669901344293439142774753027651331595310170,7991961705168306560635376734,220668399459952862018772237913366631520,69909253375505328485190044750948,8533844406189608695457748070,69691375927705657841269740213363,8207183557138646914501284980,35977477782177113891785483189301301286638712,1051738321682768973370496,8615847119681389467405227140,6260037544865965948817297159417949220222023311629475562315051902026050231702665,565232676908339335781865885956936869,2414407931172433460730649663585242562062835322557608,1051739150345117590459563,4736713131391332170481079675160967386290,28558900526089675608296515823441079,168648703903226267409763872760942752521554420126353782314168,35977481769942230884947707555599755115599042,35977477782177113891785482612840548983215301,2415138681991098910810517937542326241702542296847564,40242687687381390667784776989447378,4586521565253371361702729918281860060375,35977477780797880323330782547177343681664219,11419337388782862133433679385254827665741583581,3353857270562387700770109290438896990509962694302849732414217999312771493800380502900839648,2415138681991098912189751506001601730393378329302245,4586521565401924166416975551269754967270,225073184779106739518758431316976524758073387832732658082528271068467955506916803203124504951887080,8425041082045989695397926121,367551338764195991251539216343724332267,69451851452853045021351550751982,1038482426519775445095665,8153984328740476376199304436,4645012186074787019535572800762,1041729107541934894617851,212692057483891332376265336474334893309,4736716620163874957330856627724289185023,1048517509358860717888768,69909257002875335211928843457794,2415424210763712664900197061250953437433021163738372,8507248038050211569595913480,1354810824476681998249876686641926335858660657643872294492017931,8507248038050141200851735821,4542522855624709901004251587637254952209,1742373334908651827593846518181374158968082,37402942344762236603158800780399892,4736716620163874957330856627724289348885,212692057483891332376265336474334696729,960849641933432878876581883946120675727643201126765856,578212478032840907416926284342531365,2967432401262328474184094277154920304842022,2967432401262328474184832146917868686906663,346276549967455585358185401227994862889,751348133574294689969554751514665679442608265607681326,2918428407213271075427886747050593991693615,289507943095071947172865141200695860520135120249568788687910121953251170358585,29856974740725743986883362989511994,406687451196372053745221999655640839260972667565591016515667504993339264777522212083004,38803182552382542878616891758654970504025405,8262800935152471970232407358,300704261041003239285361622003916978800663041344,528804409460183296001569242201822529,4391781955663803750406031209049205347651,92410168423583638778480181546275187202305370010009252756067663,94017303240874187623720959104145949752459698901946896305788241,8615833542823565050775147878,8451637450077722649916708238,19784816082871082277359762944422904063859436736657593745,173086936721102476723399191274286866193139825959482280023445,1390409297877916981880997959618962815896732666196211576604824985,22068054008985275126069263197410729,7871414958709310950802923951620280750800782463153710896563,32453915510864520979688439368881591,32453915510864815857366645963199928,29856974723800339592255804840252858,307072032952570814113705351774661449148,166629028515148159204817131240990416390738273211838,574742832098055936770590872246799425410737326325634496,29856974723795912049418941108753858,10876822690042651923340872773788626654939255027765353548551387452867,25963385847162776283964542435726788,40242836246231324739686424162866629,2463369306513233416667734053349855175618135320532424,212692057483891332671521334645841368521,32453885830526723620927572768200139,26937060408415727870973357081531852,212692057483891332671521334645841368525,212692057483949362586656416933098821070,265862232723678548598811133839222773202,32454083905769155516305810110485973,2918428407213271075424344846087652191409622,4736724327786591513478630894235364529623,766340221607835540268095582829179877995803059702044121,578198365717096877491838188718495194,8615837084598515163938788827,554506273035526762797588609878529501,1372891053782887943859381165495059935770312229176961791858677217,367550121552175152984178522314863154659,306406850997707571493576216103361844708,335649866904975720697459971429529425381,771894695271926665600055896165110238664608898889577197650436151553556583911,6364974125737283752326003724122080292025245000686029839516576555194799502759402,559878120757253355600389289494287855,739981020164367098475315085114092682236245019194409928071378859147158197754,20181111024991119207273578605990786136092427311636387325,34098123910056359200287076750847]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5899598058567367812943723420862207614706367403427585687710729839167305263636886078858784509359952991478051129326842416811468625128988253141774605867654273536670779086807483809457974883923209485382669790777481865999247151520903180173458250284208069467202610848983035856403431072110981674468567495534715820731349933717345423968960546513979317992547777860309748634204344458702077273624760017325691645603247242227751038936879259771890676707832106446815764020165833180867289552557074924472747771942943530307506465839000678286115953353202221458665546031719171421448031142638904885368376760368147825081533898629666145089620117189189824183424757194320305168292479003172976139760342856336495370755731260112503694409734880133107448598077715442815890240591423271579371018861294888278551012687122604238121682134303371690851284818432519613629512926982196751008285376447473767542359041156119587242098884812420277790284799823035460636639228164818491419280435500387691648054168596401529136251348172992873372238883069404581136334704875308471098229201199975743917511802280251706644027741673707070838769708351958785214798735028171367900393603886276368565996494266941539034031765045597922272105726393518238905107076962907548679203488950884986034058036904579302418799118520188365909696667541880027303450835226564064751584999770727551589880486079228747074965224384177785033390976622846337935854812222976393020556086965399272389264081550711330169837156422084706524257766033131303404611234457682555035852563093455203318535086394665455624394211108351077259031718012936592209393414792537334813104664991849268252533864815061598451081655707625603125733953630732497821710245922970217609581303627327851167563914958858710048031397522980718277992650553319054357165838495426600511208014214693840762158232784156968054606124522882896583671413497843187634903954258906593553301169215545751618148898188436091606157063270815678019814450838423752898501286070276779675520470203978387821169530277251671894213034390098702861480503762887989762421113155255212637727187303543251498208972706027454737463769425960563229998942546166375220797727788348138674570844178643020632148338032036079950615350645016924865688586097714627835556209726492841875726456294405508297315709960914144195341713197942556067518752947142059875486407066219745982456485723159010896188538436407348751328048688486936834495601557389612606967737933495988095070033716968996651715529189415907363382086058491522068380404488351698579466275455738884946938063105047708763618180947748676047884297612551717463540005159580170597224713394626043373959881255735311384953515866096978963693693462369202548287502565137604397998763827114170991482674994513098297747438965541436845905801258816243644915046617259327364675877207942551484276559109860834098893767966297602641175929350654973458798558625641279720138751036537862254677605353578973158716032799158291658722874091028333132030993377553594154606926444914049135930164667618240735660622094103237920331994168261639417581486653356643014919595506583327567304746783521159822245071007443155248714671626697903625649469054575852188656360997644342233532945692908550955116038701776258886134197062242048972444049399739265722461470495597507004124566707451989638664314424077835654906898834836643106737581307164207795018790400744056118778245623995073015195259057977119711045985957522479967394412471025128547572238967803495483624284862415373988974025657729240742616143502108707277366673593054063042001657105462116545229823185434913900070881)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [774324109985996943881590430284783160887641737439929771569867579684783494674,4601143073355558255924246928460346299923,570896480361783624690214555511232022,3644650234838350151290476467747,244591987919657471765626490882205586981,6446390438482355623969961732126332802876612191243039107212344352637639723161150,48990582713594545582215954244276987983862187996388420657997067817798545477057222211,2504645057800341886315318076258040196666992,212692057483930019773488526476635313851,124841914769433542761540433517673216558477092527130342261973297327312387422828371460069064,11196286375336947703620743047585561302916437768,32453915510862602248077800548439824,1017130215942056732603035441635894405688112671858243868101035760735277687419435375466265024881675393281329383708543,124841914769433542761540433517673216558477092527130342261973297327312387422828371460069294,21156323096139013282231220428560891879600215596075359928087943270984797082904654208652622960025971147754148852066132955338717,21156323096139915177626972364282117718809084188743958769304283805853895652339854722204415995791896601849973877891113695680487,20655856813138534913603087104962062367527640916869093352,1860308493751239785592362865811277724603573518064543951001915741753417617668937710,6155232508262548950561733184798073000852373215417459677167,97862542318201067939716975343545951404964786609742745091988330822460422076234982961720128513545860616581522043739768503391684116770888327657289511002659394525183]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 19994961585897001915685148299627551114985904102916003381869177468411425522783926343696140665798208759565377252436851977001813226532569781642255117094306626024062419585096995518438168111814585430927202980961123274428992827011402183489827874254035008015936315008093523316198360433172810798714805165810708986311348720866800486379821535095440913606495228044792621978708873387110372034600079596741543884158562520100073360910949418820081357708439030907534055288868712235244357914841320030806903192580683042554597811383423726684714597815399185851668809917765269008134002322892452289513308622711030313403461189349539697115638542846083907449602530531029213017356142506643779023014646915837347034242519064948695021812955426722261794321022447895415951503276871626409484112416995514213802731505904874395535127441449614117018436797751569879785520885324256114137085292496801274720065471318589902245843604127465719703656220055355794618802995578687025415223195273888245066173172790892190356175536832709093664934558320615113319249041689963142878899436784551505912215374731116372186442239878079994104482720553810350465824563916344896833230918144232478559447469074641029480652526763354565605770260694147979784649846167011825994327646716975030952485607517617827440515527193965536504526734598279445763436209182043925455008529107285004982858645121019571878987729461091779631013181343506836571431083507724532703704398799581699744158394101418986718377721798593617891582813675279227717109080205007686514050092937766331868218476358733800337172635491930749460816967154144120457315424704382974864506492915199876662484142360314193724421011105161660756332228726109807225646154357559390013019375291101986157078146263489002301713813215114152989417683903054007835255025503316701688270688389396931483229917666506735065766679350939445081823501789911196265233041065765749776773155236569230352226345024404099175787857456071285753891352000969201867575917801169096047482915612241353816673168790377372605347986978345364066528235947579580095524259244834929929344709734857606601367375668158359861976637445967869262090945872177951035054365890167077695336895458476489775678639323283308867327206552165766411464557816623928705839942824326515442481554064713693099293007838562523731373835048128524507677965991564805097311229510289515617639641375636922621402065874202270347577897345487914139184644697233623070587876208541744123703462214839238072899055705686178995893471576196296232244620863690687094075211192279337351449856572693625881774900303218440338768518084992776936880394733885955361287689935447883322823435086221151138569079628785920137981484664138957746551114875319156906144637484286718734805614354719482800425493734563142429186774269161255863323473543462497479950264852889017618967242693195323233677580438334141063460325290877903806148862724093642432889607597637604171157861836491917902621209941249)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [766338759793916995195297587308010089597206027119499575,40242836246230734317731287641004349,2967424424514961720571480360585925724608830,69917103882853906500916520687944,1393297513490070557239882735224186189296008296441398305892729152205914542672284601968295389152600289063806626419129601028538404378908353250826569,48977501823362532398586798868216072818276751876356104547596446119950841245063027019,70294111196559961901466621217334722730915868901084896451777293734233905250850455866849725753964011278227268080568583166284,3000201921885673449402567239924660225786459632979168967559078710328306208087943994245435088237700341907537051548854894055248072120653,3061200655156331376313292351975808067262061248637436932212829261101827876859667757952314525171991412625679658190005772635485503592782,730042505424988686621409036672413765584715422274484571431944824264887212367,45615444405498849489114062918998790031823548944494847372226247228994160214607700790427226571964387247148785602365621037799760,6446390438482271700827106713416306321923379693200740846274979770903414599424337,52141868039476187065841263506274483859344341337603181312096163770285241429848594770,69610105912678228122710717496033493837609606690752665536510334145608956403127369160955846782320165696495718297838683265363,69610105912678209768002555348927988319370117432351806329625484307656017897716686795348569685311310792688623250468117780823,581468334656936321116420157699841595580238931248276258184620245258062996288143220312987164480759183976513857243591915266480472,169727697485362616961278808487142097387270147150406159014233,170806574346132202717563084794255915052537739492423414946138,1354653332519967716377927676234699088635134280938626756399700318,3353963145839120261631778764115739351471351806822357292146924562857465404019462362923899236,20179914781753025256308332985629552010063358032554858855,570245987637894814529565368285401554836265859846158874932006697222159212091182293250375936086625004307481152877593208853469557,22480545126190711758698715841976545056866867576,1038482426398829167843705,35977479111486407678588674061751723462072699,406687451196372716366791184884065712586869476334073713169403122197005444867951681444220,42270086665949168134544116360845693,356253467677401254324134727081488980350,25963385923326578695254068902140287,91717301461705894771674126523603128642096358922624,4736716620163884628737413544757686573441,29856974740725743986883362721012098,11419337386788046385995905067534283300813937027,574742832098170289591184447129224435562691558728145284,2472506591164674526294786343505337370932452396210566,126764632968600557959,69017936546041208619382311557512,26773998929514030035176186486004105,2891153977561854609932802018628774408591755,2923821084786264702425285980942224156891533,25963385923326578695254068902140302,20771574463036098654976681659603344,960859507292541320435064824582874571039708229999106450,3010980567886529650049082850984933853370772,39149222196728383731243408664928420270924805462234666767579958134833824055230011634396569183448015401454328371070401625505615914834326,32453915541088109462127916481747351,8533844848983805534306933145,786912895322542932229871424977576455312912316806309896927090943412284791194,432609954070112092500637492017640931336917069636546028980607873514967075386231927970205,52311041187692310550923016688609014304853005369832060551361621765395588897742887331,6446390438590208574675022860953338102978151172741627546789431711200960953031080,6446390438482271700827106713416306321923382351900131244542266463564134766188972,40242836246231619959664596085021104,432609939246916965597328193451031278427381927194565477866759194544233710543985684093366,532374113550425989996183958428162487,162077401921128885741340152958872471186845817359661470423484,423078719986291304201134007275988829064966483384237110778520984012537578588045976902079,23640156571502753425138049059423699214926977477,3228121443172518201237232031635500232192204018090960260887627132590558228622128752506116242314276680613274578541290297816,432609961481713080451975872416340826875174556219041403242910077482543941361356251437530,52808831379323532875048948353161363620714234817962658257261033003087614846492056028,776974380594695104606787904471168587059874689578939735237941196970998733277,38268560430854441592262147455423634257485494563403659109762786411060563529183525212709819919471779446370440100317540042234820363917792,2415138503574247622696872427866416458265766639278568,70990108234013073984521632512917756274767831891985671408544397812181982796953551628480510011021506101953253163073422858729,227086230619795392432067359551313084064415158741884707210454605204566764001770,2414410741082662029201439871601556380259405950720491,265862476112590163722935971660000827887,6384875891277244159191278014448807204735670200745736002622361873380619738782192,319696209941879256575540157601354783218,2618687355909423154509396461658160027284845976601847485828077396764727955863800157386688083511105556273576337485557029092599520550183889902070,38944762012251852807282781030685175,294727530651391387434782125057996317146363304442,71887843543191725812332666615626253635047422354934621814156804712512214531195278680833723880453769692198656334834216049148,69691375927707477293315879180799]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3584877419938756341702201865115445267459675290448349495567364148335782394865158674810130400357481803883140365757976023616610734334122030190680797173125128529735535774249541168769805183097232000253325753179240154294722623419857124755231420075570651153274340817755192714635623225114206620208934132629159157185565656763028074996565606699967380691511987346588822991850692032688526938187703203696036930791783982261569991112664220762381337577410309876101397943108467404851303563367304200057163472040148403212294427497042349001115642026932652872748029092882811283868956737878983015867211645572274678798275358631202736285292192463698730338878194393438884186192332593057554397873079386671598370542228092637749064055701047523270630963072266011129580992421361772119069622394839590972788618762474742875310191554124896200779971108089929459596964708871156995753202072570921312897682987555689139437291993468983963603588555609267461853377233339273817556662550888062055674800350295965092325872609432379274741120499716638638248424320439887677856727076995664393179657323701023020929980953857040920743968052141570392348142621232495169308052725803427209544188587389554228480212723785509958884844935409326556738181452651041156074576980208951705539963578330682150934511075162331246609297637728604930549485220019660179890755857033980306589719282717933214272799696836238073797128579183093895279142761909422872104823944748665576990674350385497941628990763810888860035577842624411245839684304396083720039991697401901291855042178513847448112714761317368861718404251829111283274524241250372049769870890267158112929932712585676659500906456965360939765732994598787278872241891982394724253327314382556849943698288528909362881759759192956995451406923938092005468112256946519780851842990300375693270227952115314826953514849777920588008785936592900831619819415887658937024635847360210697240223744015981528757740704922102637871653506651243977455529379469401092144621049040572141584174654663971715780342526855631848315161043324579522338873499143799196311720464995352337560332249064568683043640561752497584968314340293340938836152241622315829077635147959556030203257240938908371827288952865621687012120502788572256755508160067135725904095388886251679942156529624096321373476277871240236022495214241420983016654940554890847131801957921901185296511653886753613354977673788084672700467886107825302834851413766879649873262246311639578658576660937692597938511582317058570291461241931947889531594859276792576346871985687888481652041438526395283854580291616035756622143360489314279651023585028884753983001525942048655845344344718162626954732486260367249646685997916384947209610798833496164599779006171997590993356575346107621958362930787500318056044779862894282335727762424490565612197537553617089311563114138310370343656229418475017439501928415817372040685032211469182640413472753664207234253636998836818521699986964327341371591419463526100205053526110478373474170670709916598263127657551930333010511975166634144059957935750450325290663884352988229975188628809243279295950981324967003062812124225796785663773792505)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1041729053478947349436931,8775371526268521215410752420813639114026334740612388041821590125225688013313473499875871639006589817895621418211711492,212692057483930019773488526476635511327,265862232723677339672991519210048068134,362234832429248399612668788736179444264,90989360950785950474512507482334849019524135656024,2967424424514961720572660952206643135912677,265862232723677339672991519210048035558,32535322501045829548710212323908328,8774372737987125451532591378447411288756319431214422089668384831151391810765364062927610639648522598465975322339810035,8207183557138646914501286645,27720648895878063055626667773544788500188892622031082446449363874752862966,20254773994821084484846604725540966086344038615076674295,11465926178686348967739307406543122293825049154502127892011795192568,8262797686615782008771681017,11465926178588269253123890519608188084087424531047250129675345828602,20254773994821106262918087665602627742318923044335229691,11725915897737782447591769446304108023801735521779815251076878277372,37212286064125713933346910029256391810718461,227087887038918622167376343892720030550523747008038028103227844210380475833086,432609939246916082092873181138924216037534481275502180990769772334626459221127143201537,39516305116586029663507417874436898685141156254421559407647890040165001997352129694162434876947699909348615232074956720678317842340619,588840849710232584274120378892004248449953095789263106769943230394099268252524358003405899020638280582438710646548115539204902,40242836246231619887554211526122396,588838186758885635677839266383799855329212569849926006854151442733401716439373860317748458307645618360596235341508756698668027,52808830474366551883870224544716174958950635712507924892540912424846852398342315007]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 454208364944301701382742509793981775222294756914815836188093737761234822263227683353494361874448374927563345058458627548262824547633062894433216685044311781083054469387317955221735071835962797558098738926358151298709214485994497539270303887610727274155827963818693272291915845173540250678958515910203857980668103322100433321222601575978659855941514072939456954778336124526796153405261213662731209917189183234306160687370564829118239039172080970970401235162384400988340226959638445393664531741921238170653646201967476151728667262119996112717432708416141848226151354611913326007672374036047620668070821705397027214935886086189851956006711669834819140849950061511398469652339405773216761309928784337204022791988663824570864579051189169007137442867443783100646603061493651243097662114620912222491120000854791536760810278764029994658366521629834905074130735980969614077616033293120063131729398197643509898238735178294051493234256552048260204581533265487156391171733608544732443011364345747248072040721733844348892512154014498061303431556913590485375854745894051823210633602333645210770749065224574421887860934071352421424791307634561032326503158182510120240490302004736940471624758933400384935899369818969472323640381661194572447381493270308815827243382096058585700060348037489136485841776024960041734412023118001521954359041409575699193744410782821784529713871156921984933143185419018316181332355946458172764647003482054708454887611817305310862362980929928868241190611846997954810932282440553304219767451549509472011135955984692005003965756047756746415180819837145678329577482783159539999488475937283903297805497090580255676584104641962687907692801903322321510930564062760351555054513533970283956782513810913998056608023598383465260459763682967253819875943439286681342095103881469083278825331926168836795767864154156078809989241136730500418009348069355415917665094978541035006704922681109728008781936655795253697257592644427031796846123919985168403586502641464862308359042152108869683898124932301840346311602925948524335038263156303524154546703117684742733035286551301947899632003073053541621964764432797511228585563970531152576555886229048084269686539941647536324856624896763129978589610108281359813883252609725666120705598465403264178382674427504572494251931173634862402555972384008347968034324474616242842976604784737163095801184156061057580213289490895846619449204223847816043668265274816229001969236966974045837507668395606573103172900734470878372136153265114060422584420880254921317311119359944810416550500090521473043846412819285966461866214389866026193476787813612248185213767324116923125590309700249153181685135159961042303379689670506291165251624299313302616958357794902132603955186844930297912179395231920631804706538719711407034863533775259245963311143238357972647635049654046724379722041393885475326390658307256925046913454406863616860863594107130862)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [588838186758888943178166391439022771511941990830956738846187757783867610589773332753860215903299119905519207776775178868071633,8774372737987125451532591378447411288756319431214422089668384831151391810765309609108434539061927644563865613572873433,21156323096134954358421533565350724084518907842648279863528183601216680907306737870862424589142500426977533238523627139341531,570245987636663201332643775861625306764518396504149950250566275838900318139893489148802726819794861445414872248406333288717540,8497327381918729018885585631840026103223828941742268742249796648633905810928633914828952301467352678055424119422426350,69610105913129588704101006970862096982225264330202921230000963730412934306149833938528036287623254765354750183883657026807,162028362063821177297879331993982585872334482673469189364985,5568291553405621275526619008666844486306585564512647709388570006101164807084515167310397794641788334400051421140861689085,8497327381918773813780429187924237252069440310627831175159741341624603810710653190666375904686260295605289551564741890,334986226650931677965757479439770066180,4736716620441197704647174095287043136776,52141868039586749904211432224180576733978828661176271465560314004602334336618962186,1222576889644747923009915058989954239321420283668036752191458817542845096484007805159045763331052851144409230255968047947180403233941156744240401,52808833188685678766110335988322854843160956569706310088566211155117118897376042258,2447292387116410474926630374973287837325404401671443,3005544026357473582090368649492814261755160,578212478047348017252301833633570073,69691372300930018442830211554586,52645795212720410680713836597823942384693231574098702978373356146563710711809285403,15239647180804524336792326574397364574360467080459470449558412361846745204103862918428,6446390438482302967824127453532983843862770356026879659664644078082012567674141,52808833188574927208114501846458004381462789580788297922879430705618646061843324190,8589247504806682855256202527,52645796117677391671892560406269131046456814345999824138047230482823316435084877088,15300377834771366985777968610787750130601633260812449165604561082428779310256836680993,69691375925493147428529279966499,15421802053945383114557234985095615373003718736715002127647539103049294345613409885476,409467113500832090871171931739723008326700377803809969403377935968043156709389233134885,4736719541137910536014763746597251587368,570911791224741243513593725497482538,1860296733616489122279996846110575847902970356423453363677502573937211406878350637,40242836246230734317731287372569902,38483127565707433666557306588250206309946360126583947531018917562874980703045789212146851508302555118825994558895,170880134158404274163000056371296169616690684919009590549940,265862476152238097264488883459977354696,8774372737987156817528570943998898134540443248263344495525272137076462241992786206234784203164302192562258253371776506,10873574467198349063817520832937343647518797700730157952124533710335]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 39277789020508763994136198723379681257623741853503957454562181468612665325190665015918256644899761083878808218492758644541825103674036393594279598265919438007715868732275952166291074067299293349016884433526059753773212928312504506722330717509226813595424297795531386252631962289820784938483145842404607130705010658813839758587646142350637531965818628676072373669263871440577528280453797079085856347494051729373908626574421647800521145084614113516146487705913665210056024913992705609153672655591958225758063421436317001804281902581343501010410439717025165401688393256010979976368350672357519977574316324463793281778931685786937840238442579196694319815350047950046244068831695804638782965519947659712270275226265523922389979657313411873374295568132018451067807800224957328413043121701973464132087264128225648539135235400615492722414684921353465673097268809809613319518086505003827750766558894285856150167040597766355449525413608935892276112904527557969106109389225603821503445297854701898012643757557239325962943668975134787117755957183607642641394618122110516281822826154451923310308174930685036560270046560681172086406951298536954699052648293456910830465462890140983176780325411069427738414629851494290860149362231432129612321885661656850529500434270481945060847890567901693668686625233054405466049743395245765449278285759331352071224293416544831695290030399397363973210909126765564053446453972204415583323640626537636163024698305876232911909455569977642005123334905866998953909321671644184514017953454998207556955971062719611097599887731569803091618759736979113069135710450694722533209173776168735543547166810278667632087933334792429738037490798412300592469248744049964527524365809117248972308139928432639342459630516351225186069863072696970301661398733146421420426421683063449388867488825718639027135259650471719867870036857263041017196595864487429753899651146038032797076753573599547437224732004077837463250200235621602132671442287816105958098503890103603942011667959913619482132449858417998509118294744769435616989679901273149541599389306508252315316365017041097092563410903009195800925670467452764393496856550309764488039696297043007488121514922203627690544889373256917908675510829692121873787012523629735752808642167339592415903832644400703271303849389803851907811907414832611993713794342774117306831266162735764167508011598433414281543964039847638011830150100132003093797182077003475811963328938660561204212333735891102106992036379077233230104334058432833540533326350053544920599541747493321256522264486232635488378884229221972435178502835016244160197299384953969417558172135407928388480184227670720548368414775505127298443951189984929300057574771232429977286937647343422681702985592233686842326157919499406041361571105705467462999298301499124610161910093294499574643146940442798141654460997218986305731765681830045670692008299951349108690447089773727500037380488373987906008155805245856597666222284857661892430377563482018)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [32453885830527166613062892896099850,2463368503621071389123249312162703929561112492744304,8497327381918744697098780876469500005319792920852215593768277291180650110852340661372050562593970344197877020672237178,35992595756868471630725904132329974140083836,11419337386788046475119125415344358490304683659,21156323096134954358421533565350724084518907842648279863528183601216680907306738183089194910110855251988247765393990316301973,70296016036545283392705206072961908505534383792319244502344938192177971675748523909567274240659799090980297979748069514903,575864963371377006923407928463656723672580127946751987925730656632178293561052618689002908693711272939555415836058799927565978,1419776809398579577685517950708556854889503891840816813195452537780937532164247453159611451969720129140704741253388961037155865566877,69610105912979263599458127333215818389659392415797131280647880951153584294661210052044606442840860233977415200081621130959,173312598803537546104189202967353131700378893046974708642023014877357240056238666952619351917997148851863564544454610220161801936,173312598803537546104189202967353131700378893046974708642023014874065427448045216887034822120303388156280110457486574441354862289,173312598803537546104189202967353131700378893046974708642023014877357240031709758466482531466464259747546843290250625564469731026,11630811622594155595318849127452682308952141618955795871157589380435091535439997587179671329773803516381523217366930183547451449316318931,21156323096134954358421533565350724084518907842648279863528183601216680907306738183089194910110855251988247765393990316302036,21156323096134954358421533565350724084518907842648279863528183601216680907306738183072858033185222300935525507504218363240149,21156323096134954358421533565350724084518907842648279863528183601216680907306737915463915650817744602506906235723880291475158,68014217538271860897356026794420175395071168122514998352133969100667412705562419824324348389950505074148085187267839237849,8748303088723140474396726130783904833924828697804848745253530309770885295942923765132416238992438379419358051430407898,67572549368250258387302615814173648259538215349223383224933194785838261501123839432768251339699380605321887318060241624795,4565710717466383537118237086519882784359009630235949340769281422308013648280797522849754663046779391578139196461772943331799703260,7991968493083681950412152541,7989550346296547512709914334,167569791112900429510562255334440992851189325097441488379615,173312598803537546104189202967353131700378893046974712260857181741112067300419902689354813494098969917183839018878460280585690848,45615444409196546320797350550578702916584642563654486000364049068299125144387979097675736716404371886520535588692599498710754,68034393828069802145367664430391455184315231766505181064918375373658724280467037114733055707664647081263405731213125721827,21156323096134954358421533565350724084518907842648280305280417689993590108626097900060973046841236141234431573245214230421221,173312598803537546104189202967353131700378893046974708642022880061167050630177934062560332291610289273506545866301816952133361383,8664785908253403306223440298168886862860941406368440066123153640120833397088332996083609376225764231739468094346731241,173312598803537546104189202967353131700378893046974708642022880061167050752810506790954392017736827256624434399798045183813197547,4565703445850726844383648613209562264052107752194192603217265471752865673086208841713244725183123470476662020037597166783262990061,557254214421226273171181866691178797181069759008647116607509520432923179968518185279213033558198222065190954783338223280168686,8248602217803986619543742937111119942044786660324148785692949791038487960876893712323616178370831992542965736899976943,173312598803537546104189202967353131700378893046974708642022880061167050752834452033780421531148676428923657980647972794521460465,2582558971696161420705753609051602061098499492510776350528342724757895618567717025251760814104309133414625085974869286642,21156323096134954358421533565350724084518907842648279863528200056864880504672177522510192120432738853262528149626605889756915,1419776809398700634194195450128501258417009474970189925678416672483792876365141929952936010579430149869854996007580347895917528063733,2582558971696161420705753609051602061098499492510776350528342724757895629894399370501834198779303812542300974114272288502,173312598803537546104189202967353131700378893046974708642023014877356235621869316749759775713136765230476392484278378107284594423,4391781955663803750406031209049205350136,4671455130719533863653081781047970969754262942735362102780160894057477483139021004189870615089778325959651954028900778962447343353,35977469805429905613830970187654329582853882,19784839101655674714924449805125863190295765884216647420,68026460479632722787827796682767949990972718124733936185976700404519329581297170498321540392835451814424666119482403561214,2582558971696161420705753609051602061098499492510776350528342724757895629894889992340719580914625284789498593480798215935,679723090015334628360016077874157749099482331625621639329239162377003811494729504787230640914564154515696374589267712,18217815304469203545624978138729131452993685961472552233569703151083326439237822620624761200245841302255470617459347571479920139007270658,2582558971696161420705753609051602061098499492510776377493229320397405872891264280941238353514504363458704780112095715077,67572549368250258387302615814173648259538215349223383224933194785838261501123839432767586238923657659745345239796070588167,362233777743949010906398364196523876107,313496047049560163957864960445401863460335181222192196945962469610343730805034187561796228251654677402110688472817376884034934648709685006,570245987636663201479441132862007805877663032667799163259484602416454368359248993187926044473032217525540095388831832195833615,20188924577049503322964019501718101238610420918420348688,70980021320426796995593974747398022760034697002305158947372937625815014775448679309173225300929047889702429860623844220689,66654640231899052599573089622641348938027754715330663806820121245041985041114714278396075019583882250673607567036031016724,8415784179855909417678016796359677644407044770970233712162346444791647630164922503909184628147147251490541682955493258,4331965722297821560845017370500500922251,546034812779717340151377757806549092681095243624867137209889545351260769377741080188702576859863310008877628594430089300647935]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4119185663924397210956480800531026711930317716127503693512982467838398427007123741771744729678020826491871012205588468361064773610336445803688763399632697213137310608152912550174520456695667945431754033639595006251971784262596053227404746973194067103822573150338878759385030238133956102733680612582807903330179173123040212444042214098721369833713128699388860436614544515390343850703768344751301582595546042727719528760812705019031788306195077191412481868561878494299566378335813491626392676563851740647917298398183575336702100371290990788733357804280202078957152334614388983185196939831715528772922643414723109175102463314112758394159720263858249226366574156932509463843701570688515029790920524799677320343965002956429287020778805849080830962376590542319182854202807779202377776905405866594384134126649218162641443288001043321583059845166841801275326660000255955013400234928901796343548678317605909069756668203108222132975890485093597673015003142643229704841559219451424666108733616798261893803057728119264475031487755868766584751291215613067205265594418969824737712368473084000230353383942496567777722867399344501219076289677029783748399022045546657184090676394854619472634335815747966906841947452964564736134883463946431461411271746760573682121930378962486336852390513233684203562025520765615308588560847838895564841982621443270970776229826074107666511951519904699254274764762302082289479880217554145817820040780104101091266833574673029583164061265996411922637871787419517271411843613205821072112511724339330637893880653828498530018365512312837750169699451400007664644286234334648467526942400262601462260045383011180237124300372791975337250218930764959828529757145591794515055064865752787403299592388064901783151377120550698965451227013242327239815270546584348116650137128495189316204657203769786362369071135851078014051517369381865118540247528063948841436161717796295616590822573296603010135839748626739168383160087467289209367270293359081222943573488103295104544742014131236198047689242529545220985349927447439733101022990301400487732515978481534995843718963524756142475488955761490059336578887907777243092795988721416404075026760073076130816930046135578482712734613192186454142178377831633005281601993414434677712052555746583734917168451545976488810942798810409785825049421167854811425585834164364684051258331535575503356956704205946777367160613883447330233737299450557887940053804200538139633697568769738299550299129702067514993678173225977038890742152374871143108070055646850285541826823223838408101732882949319399652097185704899894382551982736889525139307973311769027942251058168445719548982105322370713686244171036056292679430640913950788823818074236764076276789145479751631180340340486532603766917237221824542074908703359586879580194148059755697317955476855612333309282860566290905463009194998771470673924805047036674296336729907934339223336289075220260576566345034310987130322006586849579620124319416003000277364405936419737148713319238171094682607981323580573043353566425611376398715603030995381229547228542571255025854848895542531815494311959322571644725183314950664792071007328033702703437561647724118293009537847106)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [993231538413450905674294972757121159702953021456758138639034647420674339549462709025391088287454950776192775594098,8581056645086065037897347337956081683525146960418700991953763516636811238323901423534354060434133786002754009867329656,570245987636663201222549120598851120046817033821244451062737526000205749823243111894618912159982908264033251342588569251324351,313531276594078434936361879928785729358418928605079202886975035634168131417335561090565619349193455729587656297246193641310403924253057535]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 24686585167130310510043052420894467776896466621574319515325924221037618395279241999249893118332597663370735006052779750983827007929095233616013656521981363495603507812097287186286427716462035802100364944878091762270765628973340702777765235625189338875929628150290248699462031510717439556791419391683451179165437101539978846051534520269202308421859212849563555298000710145058337501227226557752800943257560513250159494770376062949231490594778480909137929739504631177755677259105455413942763569371960145071826380679301634584165814462828065004709752904888893092455903151550718185267942214427861242796222565561785731204554201396598403116860580389754930889783217979128779806194478345522530085043937732423822431317098510783964197960228697830164791582431661908711294238995646139216890204172370311945096494042458306527473149141526819804806709631308848838484217869756897940247514320214288439684490840136090685996827458791594280727062025700183854399546224620269992962710890562015054169533123324015481022334744624338141897470385923606761547935610032357167964056504909174697001896229655982097639013023845893387072140866380540500935972074346936717934868669955421050498445154259515846560321783016080550771709141808136505278381755299463838070137227625044620050013717050907979352299230002822139618145163287824687719275699995362985050659982542301029065019766172407713064258810755703454159894805290610830941842241176609588055638263758537328107395624410559331517535509659330478833114577185518296767698804790293992468504704310626266724136326504105662261554443816943113370798969142202896916955985402862014083174512981554550871934672888917068493367344555558904616822821813326508845781679555247488781449579047040649650991297684069085749073838443456100220793142308474790162854733223812042145676856265379332896045202941542872547477591016727037900603300329842267553167004338398212783427493061040907088545820390809021940060260838663026306080229747512742005775494634500409921648837752193739908816485414372070890215245788066928400573419753715421665814801416223255069440612824720730669446846780555258946730835890579302079640678755737537445302373540352006767637768888222510277646717962138655021498586150331917267905735470069426345197642007160555341606654900198234988742668256393037074907656183945682114985965228277343078518008179042887526444008690241480313072507168285570898114164226670473045292046977356591748098655287554521595789443348572383713381405951157594265465126950511473186112598884626278922154981152409498246198163725603761508641634498074662674768245773224560016020640016176173782148294865444650252831296372596042107902931259837346222994058748706884476765248727716316267146612182220058915785761839359927381664816889407870038273318934926964047314127875010212248055369846020110148060691351831242981414094591164526725278601873578365915815026235510809981432334052201163085074562026)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4697647403547601098954607749058781448363332842765478472808068044756320193422983271217482555649039551091024458]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 75 s9 8704 (Replay.Compact.unpack 75 8704 247413488547251633038938548481212878037087655704347630157297590629372831771798715813318278154789696591045562264791869167246974162386345098724316774784092282482333125685206573051757409571822051615086122952822388840013179044931477682467800894268947415225757477410583113329961662157228623141189936638401561321676633306729318473665388208933355551042656406296476951414913856450811535894662662100305041787978352058672442137111805069053)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119410592241661899874042875720916786556441639385326317346786936691930806878760 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 8778
  rw [show get s10 8778 = 119410592241661899874042875720916786556441639385326317346786936691930806878760 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119410592241661899874042875720916786556441639385326317346786936691930806878760)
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
    (b64 : f 64 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119410592241661899874042875720916786556441639385326317346786936691930806878760 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (119410592241661899874042875720916786556441639385326317346786936691930806878760 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=66 ∨ z.val=99 ∨ z.val=100 ∨ z.val=103 ∨ z.val=120 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=135 ∨ z.val=138 ∨ z.val=155 ∨ z.val=156 ∨ z.val=168 ∨ z.val=173 ∨ z.val=181 ∨ z.val=192 ∨ z.val=227 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b4,b12,b13,b20,b22,b26,b33,b49,b50,b51,b60,b61,b64,b65,b67,b69,b77,b78,b84,b86,b90,b96,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
