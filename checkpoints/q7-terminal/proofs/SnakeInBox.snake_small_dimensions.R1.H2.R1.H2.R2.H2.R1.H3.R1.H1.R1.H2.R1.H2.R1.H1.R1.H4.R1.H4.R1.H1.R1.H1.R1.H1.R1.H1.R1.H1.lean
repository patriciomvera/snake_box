import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 39729766433) (leaf 138003676356763))) (.fork (leaf 466329117457) (.fork (leaf 4407807) (leaf 85214231748627)))) (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 442166977231) (leaf 56628540203047))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 23 47 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (.fork (leaf 4506053) (leaf 52615184480)) (.fork (leaf 56630687883271) (leaf 55597677)))) (.fork (.fork (leaf 42548682827) (.fork (leaf 1228109365533442170262822191216) (leaf 4522399))) (.fork (.fork (leaf 16404059292234702979) (leaf 139104396091565)) (.fork (leaf 462973264647) (leaf 140200551768223))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))) (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 125908377247941) (leaf 51004375112)))) (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 1000319630567095617528907464724) (leaf 41233498071043))) (.fork (.fork (leaf 41206341687) (leaf 434381398715)) (.fork (leaf 53328528777241) (leaf 114912724033677))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105014166282395) (.fork (leaf 4522455) (leaf 87421576536091))) (.fork (.fork (leaf 56318661) (leaf 4391265)) (.fork (leaf 787387293610796814962434359326) (leaf 113811198713999)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 53332555800657))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43219853397) (.fork (leaf 440421933773) (leaf 4489677))) (.fork (.fork (leaf 138005018599635) (leaf 68725987057693)) (.fork (leaf 38118957065) (leaf 99509627953189)))) (.fork (.fork (leaf 4473219) (.fork (leaf 34636831121435) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 4399639) (leaf 125909316427875))))) :=
  ⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 123709085524113))) (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 53332555800661) (leaf 139105066770555)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 69825498701911) (leaf 52828443)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))))) :=
  ⟨⟨⟨(monoC true 12 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 1 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 85218258280467) (leaf 460020114175))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 4571533) (leaf 54139323)))) (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 44535523155985) (leaf 140204444672183))) (.fork (.fork (leaf 4522401) (leaf 89618989211651)) (.fork (leaf 4506029) (leaf 4424189))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96211495673899) (.fork (leaf 4538837) (leaf 69827243663423))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 123710025097375) (leaf 88520954880137)))) (.fork (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 40133852209159)) (.fork (leaf 99509627953203) (leaf 136903762026649))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 102815008776219) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (leaf 72020360486915)))) (.fork (.fork (leaf 51809779796) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 435992208065) (leaf 53330676293657))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 62125695672337))) (.fork (.fork (leaf 16079800114231795843) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341)))) (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 476933612333))) (.fork (.fork (leaf 140204578889951) (leaf 96214717030447)) (.fork (leaf 15976165094388424707) (leaf 43756789853))))) :=
  ⟨⟨⟨(monoC true 25 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 20 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 4440523))) (.fork (.fork (leaf 4538779) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 450892194535) (.fork (leaf 137996964618299) (leaf 4424185))) (.fork (.fork (leaf 139105067229307) (leaf 95111044505613)) (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086))))) :=
  ⟨⟨⟨(monoC true 7 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 138003407790235) (leaf 112706183635021)) (.fork (leaf 4407791) (leaf 85216110829595)))) (.fork (.fork (leaf 15940131898786537499) (.fork (leaf 44964896879) (leaf 4489613))) (.fork (.fork (leaf 44535523156041) (leaf 4424097)) (.fork (leaf 4424109) (leaf 4440533))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587973) (.fork (leaf 55614063) (leaf 53565813))) (.fork (.fork (leaf 4424177) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 130307497500845) (leaf 56548065))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(monoC true 5 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 54663675) (leaf 123709085573265))) (.fork (.fork (leaf 58384665) (leaf 1252872095844639916863203786938)) (.fork (leaf 51407077454) (leaf 4473317)))) (.fork (.fork (leaf 453979579121) (.fork (leaf 42334217707533) (leaf 866625127531762202371785605150))) (.fork (.fork (leaf 623) (leaf 53205321)) (.fork (leaf 53330676293661) (leaf 121510062301325))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 16516610251866202171) (leaf 461496689413))) (.fork (.fork (leaf 42686259806) (leaf 444985893593)) (.fork (leaf 4489679) (leaf 44535388905489)))) (.fork (.fork (leaf 58203051) (.fork (leaf 135804653068499) (leaf 4276505))) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 647))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587981) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (.fork (leaf 68725718556701) (leaf 575)) (.fork (leaf 1168683104938148213610415063128) (leaf 4530727)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 99515801968661)) (.fork (leaf 48051224604) (leaf 137997233119323))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (leaf 95115071037453) (.fork (leaf 4522451) (leaf 117111747322053)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 14844279480323) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 53332689936415) (leaf 4972718)) (.fork (leaf 53008689) (leaf 53330676293663))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (.fork (leaf 35737416622125) (leaf 4407767)) (.fork (leaf 85218258542619) (leaf 68727060930605)))) (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 443643552467))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 4489725))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 123709890896077) (leaf 57613155)) (.fork (leaf 132503030833297) (leaf 53332555767837)))) (.fork (.fork (leaf 99509359501333) (.fork (leaf 136904298930329) (leaf 4374813))) (.fork (.fork (leaf 16228415060087103611) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 4325697))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 123709085556881))) (.fork (.fork (leaf 137997098901619) (leaf 72020360519683)) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 95117218521101) (leaf 631))) (.fork (.fork (leaf 437334549187) (leaf 121509793800269)) (.fork (leaf 1228113899115946189564484649072) (leaf 4506031))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 138004481728715) (leaf 105015642808479))) (.fork (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504)) (.fork (leaf 132505178595533) (leaf 62127843385361)))) (.fork (.fork (leaf 58399683) (.fork (leaf 85214097530891) (leaf 16079734143533146123))) (.fork (.fork (leaf 458543538941) (leaf 136901614297269)) (.fork (leaf 655) (leaf 67623924883483))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 31 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 473577759523))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557)))) (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 123709085196433))) (.fork (.fork (leaf 55073325) (leaf 4497955)) (.fork (leaf 140204713140347) (leaf 4506001))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),⟨(monoC true 7 4 (by decide)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 48934106505241)) (.fork (leaf 4432411) (leaf 16079778123998781467)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 458812007165) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 665) (leaf 35738356211759)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 4391263) (leaf 635)) (.fork (leaf 35737953558581) (leaf 437603017411)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 123709622493385) (leaf 80823433846787)) (.fork (leaf 1129071441495703231432567619656) (leaf 16516663028425121947))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 4424161) (leaf 54532587)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 35736342732817)) (.fork (leaf 114912724033613) (leaf 4309361))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 122606352326811) (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 5014110) (leaf 54303183)))) (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 58186665))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 4456887) (leaf 645))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53778831) (.fork (leaf 4506061) (leaf 57645927))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4497955)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 54876693) (leaf 4210987)) (.fork (leaf 132505178546321) (leaf 137997233119347))))) :=
  ⟨⟨⟨(monoC true 6 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (.fork (leaf 124808194449539) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 139103322218701)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 85216110796811))) (.fork (.fork (leaf 67627146567723) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 45501833335))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 58006419) (leaf 4555181)) (.fork (leaf 4440573) (leaf 4587989)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 1005271996146377638875499642902) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 140202833862815) (leaf 114912455172233))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 123705863954577))) (.fork (.fork (leaf 53332555767885) (leaf 136904298930377)) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139)))) (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (.fork (leaf 4260161) (leaf 4588001)) (.fork (leaf 448073278175) (leaf 114912724066449))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384685) (.fork (leaf 130304007577645) (leaf 4522491))) (.fork (.fork (leaf 51944013910) (leaf 454248047345)) (.fork (leaf 629) (leaf 53330676293649)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 822024830477183337389646970892) (leaf 16228362279233740827))) (.fork (.fork (leaf 138004616012003) (leaf 461765157637)) (.fork (leaf 124802288115811) (leaf 4358463))))) :=
  ⟨⟨⟨(endC h 21 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 445254361817) (leaf 62128917192777))) (.fork (.fork (leaf 58383297) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 67624193450011))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 134705544077493) (leaf 99513654485013))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 5 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 52231030431771) (leaf 4571547))) (.fork (leaf 56892171) (.fork (leaf 129207851311203) (leaf 55056939)))) (.fork (.fork (leaf 137996964552795) (.fork (leaf 4391251) (leaf 4456953))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)) (.fork (leaf 139105067163771) (leaf 95115071070253))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4571537))) (.fork (.fork (leaf 452368769771) (leaf 123709890928845)) (.fork (leaf 112713566560333) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 85218258313243) (leaf 15935627749403353115))) (.fork (.fork (leaf 56138415) (leaf 871577492225609516479488393296)) (.fork (leaf 671) (leaf 69823350956087))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54122937) (.fork (leaf 53331750412365) (leaf 473980461859))) (.fork (.fork (leaf 4440493) (leaf 846815668756404478836625424406)) (.fork (leaf 4473301) (leaf 455590388467)))) (.fork (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 4456945))) (.fork (.fork (leaf 470758843163) (leaf 40133315338247)) (.fork (leaf 67626341195803) (leaf 89620063739907))))) :=
  ⟨⟨⟨(monoC true 8 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 139104127393965) (leaf 87421577486363)) (.fork (leaf 463241732871) (leaf 46440415236)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))) (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 72018749874179) (leaf 4407803))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 8 (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309293) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 4506085) (leaf 4522389)) (.fork (leaf 55433817) (leaf 435857973953)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 57269049) (leaf 35737416605713))) (.fork (.fork (leaf 16512106102483017787) (leaf 56351433)) (.fork (leaf 113811198828687) (leaf 54335955))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(incC true 3 7 2 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506063) (.fork (leaf 62128917192781) (leaf 476799378221))) (.fork (.fork (leaf 15976151900248694787) (leaf 4522391)) (.fork (leaf 55827081) (leaf 43488321625)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 440690401997) (leaf 136905641074869))) (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 132507191861423))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 48185458718) (leaf 127008828055651))) (.fork (.fork (leaf 55024167) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (leaf 58384727)))) (.fork (.fork (leaf 4571563) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 69825498701855))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 18143888220177) (leaf 121510062301381))) (.fork (.fork (leaf 88521357615255) (leaf 467805692693)) (.fork (leaf 8246941245443) (leaf 26941189365777)))) (.fork (.fork (leaf 4456919) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 460288582399)) (.fork (leaf 123709890961617) (leaf 96217938927759))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192783) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 4424141))) (.fork (.fork (leaf 68725987057741) (leaf 99513654485043)) (.fork (leaf 4473289) (leaf 16223910910703919227))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 46732801155093))) (.fork (.fork (leaf 47245819920) (leaf 4358465)) (.fork (leaf 133606032564323) (leaf 132505178579089)))) (.fork (.fork (leaf 137997098901611) (.fork (leaf 58384695) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 4440517) (leaf 42414448713)) (.fork (leaf 53401953) (leaf 1228113899115955196763739390064))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),⟨(endC h 26 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 56498907) (leaf 140200551833775))) (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (.fork (leaf 131403384971311) (leaf 140204578693311)) (.fork (leaf 85216110813211) (leaf 4407751))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16084264681195659291) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 44025258081)) (.fork (leaf 35738221977645) (leaf 442032743119)))) (.fork (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 57826173) (leaf 39192829977))) (.fork (.fork (leaf 466194883345) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 470624609051) (leaf 13745036271623)) (.fork (leaf 97318524526737) (leaf 136904298930389)))) (.fork (.fork (leaf 89619526868995) (.fork (leaf 62129856700463) (leaf 16512158879041937563))) (.fork (.fork (leaf 139104127590573) (leaf 463107498759)) (.fork (leaf 4342033) (leaf 792339658304644129070137147424))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456929) (.fork (leaf 4505999) (leaf 132506252353743))) (.fork (.fork (leaf 58384657) (leaf 138004481400955)) (.fork (leaf 51272843340) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 41743278143))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 1178595087880760525202285363292)) (.fork (leaf 53188935) (leaf 53328528777233))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 119311039013061) (leaf 16512123694669062235)) (.fork (leaf 56335047) (leaf 5014111)))) (.fork (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 4260121) (leaf 54628696190))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (.fork (leaf 440556167885) (leaf 4538829)) (.fork (leaf 139104933028021) (leaf 472235418401)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (.fork (leaf 4505987) (leaf 140203907735759)) (.fork (leaf 4407707) (leaf 54893079))))) :=
  ⟨⟨⟨(monoC true 17 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243755) (.fork (leaf 132506252353681) (leaf 137997233119339))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 50467438656) (leaf 116008879808643)))) (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (.fork (leaf 4972590) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 48933972287513))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905775325399) (.fork (leaf 16404006515675783203) (leaf 48933703852041))) (.fork (.fork (leaf 460154348287) (leaf 679)) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 4571553) (.fork (leaf 4571565) (leaf 4465183))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42951385169) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))) (.fork (.fork (leaf 4342045) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 4292929) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (leaf 72019286777859))))) :=
  ⟨⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 1158785629216065251710269030484) (leaf 48930482233367))) (.fork (.fork (leaf 42280214599) (leaf 4440541)) (.fork (leaf 53385567) (leaf 53332555735117)))) (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 136904298930391) (leaf 4374811))) (.fork (.fork (leaf 16223858129850556443) (leaf 138004750229731)) (.fork (leaf 1188499817268455151218130681952) (leaf 985452865374135659451705769998))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709085573325) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (.fork (leaf 48934106603545) (leaf 140204578824415)) (.fork (leaf 85214097530899) (leaf 16084238292916330507)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 43891023967))) (.fork (.fork (leaf 441898509007) (leaf 57809787)) (.fork (leaf 39058595863) (leaf 4473305))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 3 (by decide +kernel)),(monoC true 28 8 (by decide))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203773255855) (.fork (leaf 466060649233) (leaf 133605898084451))) (.fork (.fork (leaf 451026428647) (leaf 137996964552763)) (.fork (leaf 4473337) (leaf 58384753)))) (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 85222151577731) (leaf 55237185))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),⟨(incC true 23 47 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 52642485) (leaf 35736342749209))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821)) (.fork (leaf 57072417) (leaf 1163730740281207899548793618518)))) (.fork (.fork (leaf 85216110796819) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 35738356146207) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 140204444672215))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),⟨(incC true 0 1 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57990033) (.fork (leaf 76424849481731) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (leaf 5218508) (.fork (leaf 140202833862863) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 4489713) (leaf 67626072694811)) (.fork (leaf 107212249784323) (leaf 4243741))))) :=
  ⟨⟨⟨(monoC true 29 8 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577420827) (.fork (leaf 127008827564131) (leaf 4538849))) (.fork (.fork (leaf 447939044063) (leaf 123709085556937)) (.fork (leaf 72019286745091) (leaf 4440571)))) (.fork (.fork (leaf 454113813233) (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 130306155323469) (leaf 62126769446957)) (.fork (leaf 16084304263614980227) (leaf 53332287299657))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 11 22 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 15 31 6 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461630923525) (.fork (leaf 673482905652448238364382052364) (leaf 4260159))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 445120127705)) (.fork (leaf 53331750395921) (leaf 58219437)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 15971647750865510403) (leaf 457335431929))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 139104664461493) (leaf 577))))) :=
  ⟨⟨⟨(incC true 20 41 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99509359386645) (.fork (leaf 4563499) (leaf 34636696870927))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 46734412161093) (leaf 133606435217507)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 58384737)) (.fork (leaf 72018481422339) (leaf 138005018534011))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 23641312026627))) (.fork (.fork (leaf 35736342732825) (leaf 88521357615247)) (.fork (leaf 12644987756547) (leaf 53332287234073)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 4473303) (leaf 4366867))) (.fork (.fork (leaf 443777786579) (leaf 53331750412305)) (.fork (leaf 124806046703747) (leaf 58039191))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555261) (.fork (leaf 643) (leaf 53762445))) (.fork (.fork (leaf 4440525) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (leaf 99509896421429) (.fork (leaf 4506057) (leaf 120406926254107))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 58384705)) (.fork (leaf 72020360585219) (leaf 130304812884013)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4473285) (leaf 62129454243913))) (.fork (.fork (leaf 633) (leaf 437468783299)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (.fork (leaf 56515293) (leaf 4407695)) (.fork (leaf 54499815) (leaf 7129)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 1262776220732490710621275799678) (leaf 85218258296859))) (.fork (.fork (leaf 16079760531812474907) (leaf 458677773053)) (.fork (leaf 871577492225609516479219892256) (leaf 657))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(limitC h true)⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 980510172086854270676569718796) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 585)) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel)),⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 39729766433) (leaf 138003676356763))) (.fork (leaf 466329117457) (.fork (leaf 4407807) (leaf 85214231748627)))) (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 442166977231) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (.fork (leaf 4506053) (leaf 52615184480)) (.fork (leaf 56630687883271) (leaf 55597677)))) (.fork (.fork (leaf 42548682827) (.fork (leaf 1228109365533442170262822191216) (leaf 4522399))) (.fork (.fork (leaf 16404059292234702979) (leaf 139104396091565)) (.fork (leaf 462973264647) (leaf 140200551768223)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))) (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 125908377247941) (leaf 51004375112)))) (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 1000319630567095617528907464724) (leaf 41233498071043))) (.fork (.fork (leaf 41206341687) (leaf 434381398715)) (.fork (leaf 53328528777241) (leaf 114912724033677))))) (.fork (.fork (.fork (leaf 105014166282395) (.fork (leaf 4522455) (leaf 87421576536091))) (.fork (.fork (leaf 56318661) (leaf 4391265)) (.fork (leaf 787387293610796814962434359326) (leaf 113811198713999)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 53332555800657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43219853397) (.fork (leaf 440421933773) (leaf 4489677))) (.fork (.fork (leaf 138005018599635) (leaf 68725987057693)) (.fork (leaf 38118957065) (leaf 99509627953189)))) (.fork (.fork (leaf 4473219) (.fork (leaf 34636831121435) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 4399639) (leaf 125909316427875))))) (.fork (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 123709085524113))) (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 53332555800661) (leaf 139105066770555)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 69825498701911) (leaf 52828443)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 85218258280467) (leaf 460020114175))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 4571533) (leaf 54139323)))) (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 44535523155985) (leaf 140204444672183))) (.fork (.fork (leaf 4522401) (leaf 89618989211651)) (.fork (leaf 4506029) (leaf 4424189))))) (.fork (.fork (.fork (leaf 96211495673899) (.fork (leaf 4538837) (leaf 69827243663423))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 123710025097375) (leaf 88520954880137)))) (.fork (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 40133852209159)) (.fork (leaf 99509627953203) (leaf 136903762026649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 102815008776219) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (leaf 72020360486915)))) (.fork (.fork (leaf 51809779796) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 435992208065) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 62125695672337))) (.fork (.fork (leaf 16079800114231795843) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341)))) (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 476933612333))) (.fork (.fork (leaf 140204578889951) (leaf 96214717030447)) (.fork (leaf 15976165094388424707) (leaf 43756789853)))))) (.fork (.fork (.fork (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 4440523))) (.fork (.fork (leaf 4538779) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 450892194535) (.fork (leaf 137996964618299) (leaf 4424185))) (.fork (.fork (leaf 139105067229307) (leaf 95111044505613)) (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086))))) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 138003407790235) (leaf 112706183635021)) (.fork (leaf 4407791) (leaf 85216110829595)))) (.fork (.fork (leaf 15940131898786537499) (.fork (leaf 44964896879) (leaf 4489613))) (.fork (.fork (leaf 44535523156041) (leaf 4424097)) (.fork (leaf 4424109) (leaf 4440533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587973) (.fork (leaf 55614063) (leaf 53565813))) (.fork (.fork (leaf 4424177) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 130307497500845) (leaf 56548065))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 54663675) (leaf 123709085573265))) (.fork (.fork (leaf 58384665) (leaf 1252872095844639916863203786938)) (.fork (leaf 51407077454) (leaf 4473317)))) (.fork (.fork (leaf 453979579121) (.fork (leaf 42334217707533) (leaf 866625127531762202371785605150))) (.fork (.fork (leaf 623) (leaf 53205321)) (.fork (leaf 53330676293661) (leaf 121510062301325)))))) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 16516610251866202171) (leaf 461496689413))) (.fork (.fork (leaf 42686259806) (leaf 444985893593)) (.fork (leaf 4489679) (leaf 44535388905489)))) (.fork (.fork (leaf 58203051) (.fork (leaf 135804653068499) (leaf 4276505))) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 647))))) (.fork (.fork (.fork (leaf 4587981) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (.fork (leaf 68725718556701) (leaf 575)) (.fork (leaf 1168683104938148213610415063128) (leaf 4530727)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 99515801968661)) (.fork (leaf 48051224604) (leaf 137997233119323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (leaf 95115071037453) (.fork (leaf 4522451) (leaf 117111747322053)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 14844279480323) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 53332689936415) (leaf 4972718)) (.fork (leaf 53008689) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (.fork (leaf 35737416622125) (leaf 4407767)) (.fork (leaf 85218258542619) (leaf 68727060930605)))) (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 443643552467))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 123709890896077) (leaf 57613155)) (.fork (leaf 132503030833297) (leaf 53332555767837)))) (.fork (.fork (leaf 99509359501333) (.fork (leaf 136904298930329) (leaf 4374813))) (.fork (.fork (leaf 16228415060087103611) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 4325697))))) (.fork (.fork (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 123709085556881))) (.fork (.fork (leaf 137997098901619) (leaf 72020360519683)) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 95117218521101) (leaf 631))) (.fork (.fork (leaf 437334549187) (leaf 121509793800269)) (.fork (leaf 1228113899115946189564484649072) (leaf 4506031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 138004481728715) (leaf 105015642808479))) (.fork (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504)) (.fork (leaf 132505178595533) (leaf 62127843385361)))) (.fork (.fork (leaf 58399683) (.fork (leaf 85214097530891) (leaf 16079734143533146123))) (.fork (.fork (leaf 458543538941) (leaf 136901614297269)) (.fork (leaf 655) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 473577759523))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557)))) (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 123709085196433))) (.fork (.fork (leaf 55073325) (leaf 4497955)) (.fork (leaf 140204713140347) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 48934106505241)) (.fork (leaf 4432411) (leaf 16079778123998781467)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 458812007165) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 665) (leaf 35738356211759)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 4391263) (leaf 635)) (.fork (leaf 35737953558581) (leaf 437603017411)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 123709622493385) (leaf 80823433846787)) (.fork (leaf 1129071441495703231432567619656) (leaf 16516663028425121947)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 4424161) (leaf 54532587)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 35736342732817)) (.fork (leaf 114912724033613) (leaf 4309361))))) (.fork (.fork (.fork (leaf 122606352326811) (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 5014110) (leaf 54303183)))) (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 58186665))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 4456887) (leaf 645)))))) (.fork (.fork (.fork (.fork (leaf 53778831) (.fork (leaf 4506061) (leaf 57645927))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4497955)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 54876693) (leaf 4210987)) (.fork (leaf 132505178546321) (leaf 137997233119347))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (.fork (leaf 124808194449539) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 139103322218701)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 85216110796811))) (.fork (.fork (leaf 67627146567723) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 45501833335))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 58006419) (leaf 4555181)) (.fork (leaf 4440573) (leaf 4587989)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 1005271996146377638875499642902) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 140202833862815) (leaf 114912455172233))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 123705863954577))) (.fork (.fork (leaf 53332555767885) (leaf 136904298930377)) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139)))) (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (.fork (leaf 4260161) (leaf 4588001)) (.fork (leaf 448073278175) (leaf 114912724066449)))))) (.fork (.fork (.fork (.fork (leaf 58384685) (.fork (leaf 130304007577645) (leaf 4522491))) (.fork (.fork (leaf 51944013910) (leaf 454248047345)) (.fork (leaf 629) (leaf 53330676293649)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 822024830477183337389646970892) (leaf 16228362279233740827))) (.fork (.fork (leaf 138004616012003) (leaf 461765157637)) (.fork (leaf 124802288115811) (leaf 4358463))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 445254361817) (leaf 62128917192777))) (.fork (.fork (leaf 58383297) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 67624193450011))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 134705544077493) (leaf 99513654485013)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 52231030431771) (leaf 4571547))) (.fork (leaf 56892171) (.fork (leaf 129207851311203) (leaf 55056939)))) (.fork (.fork (leaf 137996964552795) (.fork (leaf 4391251) (leaf 4456953))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)) (.fork (leaf 139105067163771) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 61029942616163) (leaf 4571537))) (.fork (.fork (leaf 452368769771) (leaf 123709890928845)) (.fork (leaf 112713566560333) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 85218258313243) (leaf 15935627749403353115))) (.fork (.fork (leaf 56138415) (leaf 871577492225609516479488393296)) (.fork (leaf 671) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 54122937) (.fork (leaf 53331750412365) (leaf 473980461859))) (.fork (.fork (leaf 4440493) (leaf 846815668756404478836625424406)) (.fork (leaf 4473301) (leaf 455590388467)))) (.fork (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 4456945))) (.fork (.fork (leaf 470758843163) (leaf 40133315338247)) (.fork (leaf 67626341195803) (leaf 89620063739907))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 139104127393965) (leaf 87421577486363)) (.fork (leaf 463241732871) (leaf 46440415236)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))) (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 72018749874179) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309293) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 4506085) (leaf 4522389)) (.fork (leaf 55433817) (leaf 435857973953)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 57269049) (leaf 35737416605713))) (.fork (.fork (leaf 16512106102483017787) (leaf 56351433)) (.fork (leaf 113811198828687) (leaf 54335955))))) (.fork (.fork (.fork (leaf 4506063) (.fork (leaf 62128917192781) (leaf 476799378221))) (.fork (.fork (leaf 15976151900248694787) (leaf 4522391)) (.fork (leaf 55827081) (leaf 43488321625)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 440690401997) (leaf 136905641074869))) (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 48185458718) (leaf 127008828055651))) (.fork (.fork (leaf 55024167) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (leaf 58384727)))) (.fork (.fork (leaf 4571563) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 18143888220177) (leaf 121510062301381))) (.fork (.fork (leaf 88521357615255) (leaf 467805692693)) (.fork (leaf 8246941245443) (leaf 26941189365777)))) (.fork (.fork (leaf 4456919) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 460288582399)) (.fork (leaf 123709890961617) (leaf 96217938927759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62128917192783) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 4424141))) (.fork (.fork (leaf 68725987057741) (leaf 99513654485043)) (.fork (leaf 4473289) (leaf 16223910910703919227))))) (.fork (.fork (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 46732801155093))) (.fork (.fork (leaf 47245819920) (leaf 4358465)) (.fork (leaf 133606032564323) (leaf 132505178579089)))) (.fork (.fork (leaf 137997098901611) (.fork (leaf 58384695) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 4440517) (leaf 42414448713)) (.fork (leaf 53401953) (leaf 1228113899115955196763739390064)))))) (.fork (.fork (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 56498907) (leaf 140200551833775))) (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (.fork (leaf 131403384971311) (leaf 140204578693311)) (.fork (leaf 85216110813211) (leaf 4407751))))) (.fork (.fork (.fork (leaf 16084264681195659291) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 44025258081)) (.fork (leaf 35738221977645) (leaf 442032743119)))) (.fork (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 57826173) (leaf 39192829977))) (.fork (.fork (leaf 466194883345) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 470624609051) (leaf 13745036271623)) (.fork (leaf 97318524526737) (leaf 136904298930389)))) (.fork (.fork (leaf 89619526868995) (.fork (leaf 62129856700463) (leaf 16512158879041937563))) (.fork (.fork (leaf 139104127590573) (leaf 463107498759)) (.fork (leaf 4342033) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 4456929) (.fork (leaf 4505999) (leaf 132506252353743))) (.fork (.fork (leaf 58384657) (leaf 138004481400955)) (.fork (leaf 51272843340) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 41743278143))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 1178595087880760525202285363292)) (.fork (leaf 53188935) (leaf 53328528777233)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 119311039013061) (leaf 16512123694669062235)) (.fork (leaf 56335047) (leaf 5014111)))) (.fork (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 4260121) (leaf 54628696190))))) (.fork (.fork (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (.fork (leaf 440556167885) (leaf 4538829)) (.fork (leaf 139104933028021) (leaf 472235418401)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (.fork (leaf 4505987) (leaf 140203907735759)) (.fork (leaf 4407707) (leaf 54893079))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243755) (.fork (leaf 132506252353681) (leaf 137997233119339))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 50467438656) (leaf 116008879808643)))) (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (.fork (leaf 4972590) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 136905775325399) (.fork (leaf 16404006515675783203) (leaf 48933703852041))) (.fork (.fork (leaf 460154348287) (leaf 679)) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 4571553) (.fork (leaf 4571565) (leaf 4465183))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)))))) (.fork (.fork (.fork (.fork (leaf 42951385169) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))) (.fork (.fork (leaf 4342045) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 4292929) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (leaf 72019286777859))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 1158785629216065251710269030484) (leaf 48930482233367))) (.fork (.fork (leaf 42280214599) (leaf 4440541)) (.fork (leaf 53385567) (leaf 53332555735117)))) (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 136904298930391) (leaf 4374811))) (.fork (.fork (leaf 16223858129850556443) (leaf 138004750229731)) (.fork (leaf 1188499817268455151218130681952) (leaf 985452865374135659451705769998))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085573325) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (.fork (leaf 48934106603545) (leaf 140204578824415)) (.fork (leaf 85214097530899) (leaf 16084238292916330507)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 43891023967))) (.fork (.fork (leaf 441898509007) (leaf 57809787)) (.fork (leaf 39058595863) (leaf 4473305))))) (.fork (.fork (.fork (leaf 140203773255855) (.fork (leaf 466060649233) (leaf 133605898084451))) (.fork (.fork (leaf 451026428647) (leaf 137996964552763)) (.fork (leaf 4473337) (leaf 58384753)))) (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 85222151577731) (leaf 55237185)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 52642485) (leaf 35736342749209))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821)) (.fork (leaf 57072417) (leaf 1163730740281207899548793618518)))) (.fork (.fork (leaf 85216110796819) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 35738356146207) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 57990033) (.fork (leaf 76424849481731) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (leaf 5218508) (.fork (leaf 140202833862863) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 4489713) (leaf 67626072694811)) (.fork (leaf 107212249784323) (leaf 4243741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577420827) (.fork (leaf 127008827564131) (leaf 4538849))) (.fork (.fork (leaf 447939044063) (leaf 123709085556937)) (.fork (leaf 72019286745091) (leaf 4440571)))) (.fork (.fork (leaf 454113813233) (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 130306155323469) (leaf 62126769446957)) (.fork (leaf 16084304263614980227) (leaf 53332287299657))))) (.fork (.fork (.fork (leaf 461630923525) (.fork (leaf 673482905652448238364382052364) (leaf 4260159))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 445120127705)) (.fork (leaf 53331750395921) (leaf 58219437)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 15971647750865510403) (leaf 457335431929))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 139104664461493) (leaf 577)))))) (.fork (.fork (.fork (.fork (leaf 99509359386645) (.fork (leaf 4563499) (leaf 34636696870927))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 46734412161093) (leaf 133606435217507)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 58384737)) (.fork (leaf 72018481422339) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 23641312026627))) (.fork (.fork (leaf 35736342732825) (leaf 88521357615247)) (.fork (leaf 12644987756547) (leaf 53332287234073)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 4473303) (leaf 4366867))) (.fork (.fork (leaf 443777786579) (leaf 53331750412305)) (.fork (leaf 124806046703747) (leaf 58039191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555261) (.fork (leaf 643) (leaf 53762445))) (.fork (.fork (leaf 4440525) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (leaf 99509896421429) (.fork (leaf 4506057) (leaf 120406926254107))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 58384705)) (.fork (leaf 72020360585219) (leaf 130304812884013)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4473285) (leaf 62129454243913))) (.fork (.fork (leaf 633) (leaf 437468783299)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (.fork (leaf 56515293) (leaf 4407695)) (.fork (leaf 54499815) (leaf 7129)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 1262776220732490710621275799678) (leaf 85218258296859))) (.fork (.fork (leaf 16079760531812474907) (leaf 458677773053)) (.fork (leaf 871577492225609516479219892256) (leaf 657))))) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 980510172086854270676569718796) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 585)) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,15575365796859970,534221407312892507806696536832839778,127596536662731886695,955101107435453978611821,958347734392426859696238,14383355602767992,127596536630518583424,8451416384296620163173814403,2520761214370643857659362973193361171401255171199131,38133178422389894449331625460338847,8451416384296690531917992097,4586521565243456971681755225444324577473,534221862874826964826637699710554313,126803903128046244051,122368679916897112283,8151540208397254207411687644,3822993396831870252159535780061,3922040688347417082706274947294,4001278522268382470115626193119,4476647504438383016675815592160,36775956705,38386766050,38923702499,40534511844,41071448293,43219194086,49125495015,51273240808,52884050153,53420986602,53957923051,54494859500,55568732397,56105668846,56642605295,57179541744,57716478193,58253414642,59327287539,59864223988,60401160437,62548906230,64159715575,64696652024,66307461369,170744811770,968393193505261845844219,971639856491031745892604,1895449268477,1901354979582,1907260625151,69233787912823995723732744212754,127989809984170758420,70363060031578063471875343061278,15624128417435949,15575371702440238,1038482444534174224814385,8507328170868614942659023180,125935917858995442007,38072566459522385006671518928236027660276088,303476245283290184458277245,955101557795416715661694,535943936503463602277570936607707525,14334971185566086,35977850630873488849076213317991452792426896,1761687081361,65232436786385990002377797505430,146312696215,170726461848,305741993610885359085577106872766697881,150605435290,145238757789,124298760606,146312434079,86238722273439383881367815941645631050595296612776,37322139533397152902651340084777389,11285402223239670384301947193794464793963794865,955102134256169019085234,162678575539,54766539188,265865153430275551564107400766810493365,1742373334908354721985746282562897027502519,40242836246231324307301269732037049,1480962035233627780052457233161561256858044,149533659581,121467850038112489918,534159391468684467396445190305714625,118260847290719539651,121467608145554379209,117432083801528930776,36707420013073708974514398740386728678363625,4377205961605675264886958593551009681902,35857698389020874101051763016595829231292911,121503834853592470001,559883588187146742138953175634088445,244597424051107799771622916636940866047]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5707900287765064255810895094935761980156413348323462897941317022339790081790310660136115735298172520761878220009697215750192621808904958495810307906042561314006213613685720399397514420282331729854059114383203578536164762515755289131176185169572542079003306198307589560206387089126285190002417592265490418714421693615978525227639072059393613295796473338745826909616520244732351808853480522646918746091179919806641873495990711266181381323531387509535035560761551909174712395618888517428473310812946539401225840462474121142089968055225312245886031925589524028557798319505735546721108644125531741085046672238607337586532579147998167823515455470669329947761687407987798857494336548594893405322812436897197941117335144816189690231842908515976098458880386088819712814417214343924922912220829281892847153129808795549340590779963668117135360454666322146152730175806627637585052871459354680486167206841870679542601301063779887724273635953891105404903577399593071187414767252148721095605934628355627509423257640487300567032472579402676372784795347845613985589338382130199606040733320464999279532339041763925425592883182242620526138289066966649771584761975456374411916401852000553594445024579180819667943622730361870132078201785966204504649947623629027406682030424761068403609205025243326479224097356617274015428781059496196181584697817507403490577708040927353449041758594026251805178441957646664269623284889004168251569686649407774381460379201535434069066470995017981305004909166727808770879222398503261991087752466244982553613522697244414891496471834736405213037236514649108157443766953526212294244884336676930717051773891078312026789732164438132248196160809586032254325448612055326332189184024499012880704264282298027689983892834233301203844283653653037266652816654953952544137064703896113942262067680289849188971896356674010328167325102896742441589345272457963895329924089714894996463445076152872876473713754656359991716926044994719413796298908321261815361611060976548196330495735702266441151299207400663148563523273168667529705486989241219294931889002816773437653542268354299801493372199507308995588246126902182113571471071013335387886637312941675811043451833939857912123641122763429820341721472507493731563654321555993199112285905816561788399153010851795085163136647798348773031102051611386070841374898698178898312222512469960030365308596326541965744555903614075537920976296062490558129021557952052948598134621957326813513071028480217097388230892838355021987318839425723500218575884649502625096482073762763715453356228032228857656587793501844251278052925530502436815033404200788028603235124605362804413453211321110634715255175763211245006069870484000315927110823324426007962096595769163309468588086666673196230776442049948970883202533873227201015476039326133098938862404609803678987299365685479960602469820822254487932535129705808032207395158563817761255465274591193248885746169757544587990594517761004005676736401748153726852385545326134827534467810160753279275157768624687579096770691589278202534862233263433757058713183048262066529175535117013794629519005735212929233296634810002662853950768958074942116797414728802312769952507522525143611938907587697656236897144634239270727061190)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [252573684006177816238196290913606439443,534321343735171469094015119241875990,546983182625080778814998620563149343,8153984033592630577723019810,38067121897598018521905897207672277835813436,106551312390378831843951,265865153430275555696232120871325012611,148461097604,9530754214083876133330965165472243595540746264406330968016103724389035,1840079803052,3644632100508856551023087981237,328339924373105307060460657119346496182,43812342201985809133755960339600055,15324652449206971,1797660381886,1803565961919,133426549441,15320253865824962,145237709517,1798198039247,1798735696597,311057201673539447808240220712296157911,148997968608,126769088193474859746,1846523040486,8262800934864224002968392425,121503641340619854570,1834710438635,15223485031092988,25151980588367353846827924534792957,14634074856264446,1786386158336,14682447462109954,145239020291,337644682622688423273093138116352283396,121467801659600868101,15421421283808007,148459787021,123125328636371276558,15131114779874064,119089606531404501779,126764729727234609940,38682501290526603175637321275183071092642586,4721985020816235739213540194724495856414,32129357318943664109058115315831583,147386503968,147924620065,70581075010332554258768285504293,1051739546661867618931497,567179788214572678761046820105851697,147386045234,4615343940339763719919879951155,15025548778312502,129132630854,3486193907448872446047302980423,4479511571471364644437851323528678314839,147386438488,14928779943711579,122296565148254540636,127161046494980150110,1051739115552189626389343,8398524109233535368553403232,8345329897430965788102202209,537896722543766716163323447144977250,126372767029025149795,8371927150906203168004215652,541466486055131295856191358529278821,545036269373536504115143668299567974,546821161032739108244619823184712551,305740289611161949215212099532488086377,38682441475266792854423040603865357403100019,4692738435204877347167925724912043529081,1051738754028333201691523,8451413137669663190292730756,125911339910,168668389893294801499050938833974037451705407354880082219927,1041729071504341245629340,121503834854666343326,126764681347112178591,123918058929422537633,4971874301383395579727426818978,124314230557874656163,8451413137669733559036908452,121936281575574475685,3367337155829698736964179202982,68800059097207241285036877648808,69235813985132034476676201386922,20402607022,1870148244399,15122317612913584,69235813985132070505473220350898,70581075010332608579074835452854,225985960004830868458990729612585735095,15623750214063034,14981562944295874,120674974606304744388,69235813991036703948119510979529,65443336313468968690506807743436,14730843690865613,135576196046,69235815202176403069772645077968,69235818830280045900932190639059,36854108303537377390136681090593521368372190,147387618271,14590089022247904,337644682622688421649509443652269511651,303082401606292808860307489078749959141,15623756119839718,121900248380509000679,54762345448,129132827625,186099059372704534510309371665287582699,329669314667782337754436636782372492272,244597423456874819511909412645270721521,212692056859965925798992848435893015538,334986226591506927531424716490396046324,46710264821,285804708894783799800961611401312801783,4392303543843333697248927160281027679231]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 85292602891623142570755019376519725993137165219666061776185767845492233483068085630315394886886014790829095465829142418880161961331447100987877493012241167598135534026616545990115923433923765421925873226808576299214993860138364578665000349174506187890974835500193985958229788637793604256954219024557619343764763777046180050208958242363901474921756510959975991942747295364388352380219382597766649739621028514031605908101326692012059312934494053489768255701910388308616957385906736177436552764224224958420700296193700729175683471174517725447641923341827524303697761985797510304461902697073944585289922757043567219820575882663312118242140711728696078373375002745713961363292223444450217364341514562381976154031178500758070612454759624685955786329939889305281781524992047706862434610267376714762382301360068906909812241498511485297282527561901535337262208129653164243128352544623848556463002422686081007502154680372376212768708173007987617834998426542338538969438303797134811585718710887709395466375643171628280297122890218443681238258919917285364206007168940510876730741385073434160317638765368508880132228631445123343392613340374702484726004144748851948867425013993311585266913408951376441232616833628116915552512820976364151872925825597438044776753056303580927240791620814383076441607775893362689296132261095135411542904072168663030551022530392421393883265300016205450032684808354729506412882669082236199827620740256164790993614894123457933450329006036370354201717396140683059066961989529989917453509406730708758395853012767862249763213563244947069215094614660153430784386522249254984380335122698869394906399807293344071516307124121072122205141855111123639106883223739102042777160890853862434232439106015407008923449829051586849428800015146532754088358639822408586947572268287341600436167459141382847938639070881664858487666925781479622878807464266460677898309861952162218699427289329592689295145479104666500126126130771658316904324323124582398718747337869924978926749693587759432261756801209985143421156263454282417855568200058447002916601939311601502083518045519626542968064097629931576714856079108975613841533124456164563640947022198132252878546964658317058873858289310030628069754581848259125235918547333289885376093085748620322857123271289744209591114685771774584558523659991046937475477655560205690938797180401200505249513979436153002124614399013654356060193926177576019485095635562783498969952588592140681662010286393641999103578497616886460972530940958984677293064943226524060257897740085284453211139466474179449010187423438617556969799328807101272977894134858941016681214065670598193609709677332585049350276278451000034128738278214627040667078526720551101836374732608598840405981826299005698785468812148924492132057683482956077224549694367551275831319255722393411772209330081425894532481624396830561317829747193726334937350666180362224813783683150216378363007552754742975412802080890452690292441652515661530442076769953604576039386325751079810687265513495764782846689656702112459590796731940111519728811730185248663024396513447413248308637226974645296383988468634828841694441447375089136933539819396019558667915050196674453693728877088981163753763485687013903884390436616281022259371956431635930214128062878533619491692784545438868799249804748714074884984458531891658348216329665197638090)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [285804709538530755002259443106014761986,148457952259,1038482426519775446144036,69699441631523972782483849450541,1798197318707,1785849222196,122296560900822832181,576495316749756603471949587488773192,37484250259842012524943799266415718,1845984662632,1038482372476579113145449,1845986104426,1857798706283,244597423456874819511891398246761239664,1031694024579704590013555,4480888184989351327566443187723625927796,301819652241779611036573086726954787344142668931,536106819703285084814494500604974215,212692057483966287548131021742082004106,7932994252207748413214790795,3070233959825051595828614075532,8451637450077511537241461904,14836409692427409,2504638410930206115896554092240310257161368,536106582018797542021481719973123228,961890536075294134080673,546977953566354837368717446662427815,64551332811331583524060514063533,4511412475452810860014040478931233117363,128386078372599272633,4511412475452820531420597395964630766785,547384156441394480949472743385011420,554116975508335499553888426063402209,555901827553456846551195784176571618,557686679598578193548503142289741027,559471531643699540545810500402910436,15276268031677675,1386191085610506874515427890443925178237589210998744897367938287,1359274873369168787400100025397210704645342310852883117376640241,66749915533571886901692125517052,68364304203378066808351541531908,68146426756463839879969295668485,67928549309549612951587049805062,67710671862635386023204803941639,67492794415721159094822558078216,14735224557114635,4575714142308998702820921644301,25963385847162481027968570221171983,147385455888,4586521565243390470135991539815485871384,305741993333568655955527711118776997145,1363493085735371655568917801755061456785850111548094548377965864,4338039321449963725856814863657,4337971620718603565688125330730,4393114347893774380113458561813904987437,65462505040969630341123549533490,274454940333379726998607161,148459984186,123918058931033347394,1897366488086045331549637654945482211057703455635328479533871327352011637464864089,4912455596463784758257938601306,303472702211391326654403935,303467979844908465599124836,69235813991036703948121926899045,8451637449356935600889206118,38682441475266792854423040459743572257477991,29857420400348812579478538015905128,27585869709377320450984302746441067,32778473654423031971094801163097453,37970849813664483375029323816408430,36997363477330665144080504037938543,32291319492581300620417374741435762,38620193939783666787487944146785652,212692057483891332819095287234980484469,3961659608259324778411347678583,4912437462133768681051288769912,321692972949234104031969997296585807225,2693854246634682870958395889019,3644650234838908665829292250492,3486193907448908483640414967165,3486193907448872446047302980990,3644650234838872628229737813375,3644650234838908665822849799552,3486193907448908483642562450817,3486193907448908483642564023682,2773092081736095763897082582403,3486193907448908474844321944964,4516285765982939033117445461381,4516266421989107470946063881606,4516285765982812925730270483847,4753999269073784576075503768968,4753999269073820604872522732937,4753999269073820613670763238794,4635142517454610866996138087819,4635142516864261006841076127116,4120096588261364548656664417677,3961659608259595000986596677007,198068764628744099781425390340964423056,4120135278462438794664872777105,4674732419752592854441660257682,4575694797429831507103957063059,4575714140242945341170752361876,4575714142308998702820923479445,4753999269073820613668615755158,4753999269073820613670764811671,4912455596463820795857493038488,4912455596463820787054957565337,4912455596463820795857494087066,4912455596463820795851050587547,3387146614605051960198850876828,27585315112239720600590357585597853,29856974738307892383682901658998174,10527187777519456040206032219439163946605876639,8451637450077511537240413603,539681574588888063160630805258147236,14735242274248101,1762224018854,1774036620711,1810011362728,1810548299177,1834173502890,1881960846763,1894310385068,44785719597174923942692205560665517,44461201043516497215909049540089262,44947978874004137306083783570953647,366884939498227134916754595730265314736,44461379309302662587322272380753329,44785977091124784314196519618745778,44786076203709068153779755927016883,45435113311025921607346067968169396,4736716620114328340358944851130610750901,352258076017783333585737262795894166966,578212002633638396551788109022762423,38803245693227757678421519636638503999542712,4736724327786593931330864671223300691385,146312172986,146312369595,146312959420,44217812128272677170821682524657086,44217990394058842542234905365321152,44218168734806821381909232891008450,528804429274476887153904025895802309,7883151592712914041070687688,346276550036751212157670131024632616394,145236661707,145238496716,145239807437,43893293574614250444038526504080847,43893650181148394655126076870432209,359576944572955039761373216648038553043,150605960660,45515886342906384077954306606962134,45516064608692549449367529447626200,142549751257,356910374003030539140900587506875373019,43567507215594198805125342282716637,147385914846,147386570207,5437267208060006130627993769441,148459918818,148457887203,148458935780,148459656677,5476881289317138299424765744615,44867027501375695995801217406473705,148998231530,45029465118952888198867122942449132,140937827821,142014453230,42918648374063510722972253082228208,36723439874639479528638573882242536914818545,125539552712201344499,126332283006326478324,69235813992955435547764557420023,37197079028318962606402960567483990202750457,37197081686774954176235296670908469469091323,123125328637445150205,124314472455802131966,124350505650867607039]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 17039646012482965643197452096081197542072808159159449862201751600430355325927809845568311069076607345690833048236950240035196894462668468637624862562127067157712608691978320864396625946374812967576982258769233400336871590996941373067086110199331263120030323786650318412215265349163306087344245665396699078175404390316861666316506116431591531160225749010715074488873549338419454837004529437332805685009843223932552518451261789278316275876551936502717371510367154669690992348618211726302825950038481814248142865787012737065889443648120029316160811886622360310770349215300959900067159499850162840570760123317986670359887982930990365454291788660550081193575970828360239538848926468314699988884569540930198926365825958223821326548938278814700216971484538314911749559937155131941817965717428565533709697749456667902418794682703090990461204489999627978932111088923425030716730634252406020725328054559098196154552140511167474420112375431084628582677326867492090644208185803389266427873756451207992860023371201951057185732231215204749862301725489129198041395314759262312605090818871170635919707225777551434103723490573546196758208931736741519488793507697343257097524811175507748770023227567319510898351218604464611512391777618325200200229371350208048677792465119801759553528978225246837065506257139369340886647595731475440996571447413247374145459271297274352118172166874589808081835711236520831637111828443136710601168897994166117648602502188418700576196827805549375475004726163603656548525585994290950853814392329414256690197078001955188071758411971035406167184126983295139729235488459934839460493783570723543836758909031238827478636928743187292227158773799635739946512640246380787576312658984427247784019417901570034182222370886129765064375237276877269262729155302843538460217491365674082330201255860133839916005169765216199147168908976584590862538806587182660164697429157952850953834235205873128322356786342156068714968585557656262781214690045842332078583395912643053225067233641314753819122918637667472496174889723338396250944482436341291532472366647620513058951540998017663919534147064539029730660195607475183673059504124770604705647872405465216222351625189474616328452041246417026215472735649804769464759333247473339077859764234994891875788899037782564197538901457792303429729842730906489450445243633238819623875551773644662620433463071863185782526514174301159012524216904499013799904550542832533478734542278974521268667956667642164607169469124281018585178279649653441309192493511483081359846968579547087435868754360049341686182670972099396208438888247645354683272675988367182030252218371957068742771733758322584703317898221004369966019504013254277987887180824059069669526932627682362017381531237575941183172780551021233969106280695981435169573828046832455472600379976610880397476327602023765293668850612725194480302113026821586575458396186906843083418175076180843529512728719233752853431030310488564349150370941566823093893064930283132615607281549346701993167728501347495937671159907331206615305940623902065053833902116436045693306847683724658144143307109318431366135851349844629587138286256634400353926488552707576927261435090800844996577734922366065743772332185955181020716677405884516277458020720923592533329477054247256546011925092289061575812422579044657861794090875798697237185652144962772676365234008849628637621567769820197487156806906318636318824848564818440966523383806043207071272164869564191335151259899933951329920136769545354348971394968359012560533098827448758598559842329479084427038350690979027562527942825356080343265681199688688654559666385447722369086401276488477689576587238027338025610429110277703823133689)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4571900057289818050750850008240311965184,127989809983096886785,8615846824533484254498002434,118693294010553800195,119053577582696928773,123125280256248845831,302755973179337207716628131762640553980991739402,301819652241782613457116206974009190088104285710,301819652241782937975669865400735973245198603794,37436641802315290639429680446252673923126804,4542657041382540230140409335880746472982,4542657041382547483695327023655794906648,37436645789999277994178184601389392822638106,124710789224084608541,125539504332078913055,4586521565243464228630873813984763254306,2529138307691264576000522259166598848621689203430950,125539552713275217448,4586521565253371375722615702271308928558,127125013299914675763,127989761602974455348,118296880485785015862,119053577583770801720,119089610778836276794,120710959421247788603,536106255205041478798066194369844796,7991968198422224904444122686,4450268961212288568267574205531140757057,120711007801370220100,4450269447990119055907772466656228513350,120674974607915554376,120711007802981029450,298741730137293544901424400766932388662967637581,8100778310805555430850565712,300704261058283284528558941824316353452202628692,2447661063330048514261707169988515966855513099671128,372203636789060907202314665587238901337,362234426820674038155536112635136317019,364892882812243869901343726755697006173,367551338803813701647151340876257695327,4476665639506340921022762554977,364225023004801158614092292968160859747,366884128112706469727761943774568814181,372865004977403111787967038859983099496,27422946894268903300566948704786026,304413576891686010984105447355374999149,38620203875944978200125131056846447,3961699507091521096030601090673,32291636424574613711617968346076787,40080557174451183692190109838808693,40080557174451331428278888808519286,32940752769724945210555534957188728,212692056859965926241804784798297757305,212692057483891333704593056964489418362,212692057483891333704539002773038962299,212692057483891332819095287234980484732,212692057483891333704593056963683686013,25800473008111698387069222691640959,1742373334908513216996843922904568436856448,36835133924361464071286379633546882,40729594281769217737377141439010435,40242836263157023957909402906171013,3005544026357473576047363135114132470994567,3049100169323353699370675084865398802060937,2983765954874533514385707160238499305461387,2940209811908653391062395210487232974395021,2967432401262328468139465179081774431311504,2836708798854573780420862062750483572135571,2814930727371633718759206087874850406602390,3021877579969678622293605116270857345144473,40242836260739172012439767942076059,180781498441604953619684714247310382748,29856826167367814509814035403675294,1742373329796781445442053279204232385271456,4393111670615706698093539061529038657196,7991961705168306560635377328,4393114347893774380114035022566208411313,1372936029090882070442649347756650670016356386603438612349097653,20051239430799757416204888411770572072635895756970104503,161562561265186265542407555804679094021409064408443177244350,64551319513147405644548123236035,8533844406189608695457748681,8262774666142148477591557835,11245428567980757497883154739335336227280108387506107057950878176986,300793513042396699627833660039170524246769243869,2480469027766967314089891468659669113226186436220642,536106195780292816667783229658470127,4542522854356996415675414636410017584882,1051738321682768973371130,961889959614541830657789,306725816185460810574775086749194765570157680384,4601143073197098295116248301415473092353,8615847119681389467405227780,291121621600943313329662244648699139847,32453915548341664379848678221158152,559878120757249813249022404762638091,300738741180654053410690347535959348660437882644,174754282868172857130928907310863842845698391074362091935514,7965372125988961606546855707,1390007563465621976419840050413235439418582985009941972152063775,7965365632212632336587396899,35977481770104668449321094406041303607514918,1051739150345117590460200,7965365337064727123680171817,8534839054684247048303482669,7989543853420790799844022063,1051739150345100408493873,536331471165347983835383558224058163,28558900526089675608296515823441716,572681550304903623136524536368699197,35536604094595250968443156842616638,35988370805846138451123387977271426370606911,70580908382810644895949970020162,93308788482254023410627614165776754932720927271605166327298692502099785,40242836246231324307301269732038474,40242687687381390667784776989448012,4586521565253371361702729918281860061009,536106195751268856071321699225802584,11419337388782862133433679385254827665741584218,319035490701515104604555241607916427099,744705912616969212429764828507537021557274558794586717759769736982265173854,1742373334908037798454323831012733081786207,4586521565401924166416975551269754967904,2546312423904358222001044354894689176233541241313130,317876188718921790901629088863432749535462856555,38944762012252738395109119047931757,3353851806806128315907097329452284049342081289752991361829251258217942853007165914395809647,8425041082045989695397926768,367551338764195991251539216343724332914,69451851452853045021351550752629,1038482426519775445096312,1390007563465636226105536190861181417618470163247392694565181308,11725915898718660408940476127141612377156951165643734910461571864449,94225426668937733758667410402839581554336429376465718358659294245787524,169747532567888794239018763135057429564841241870726171039621,764385595246628576763696737939942343952331811816686503737484198616055781258,44866938403547513268572036190738316,4601143073197098299838614784285118306189,529029348126754341461529853692057486,64571188210913269085731784071056,120674877847670691729,1845983942546,124710547331526498195,1354855793747456564142359629643272507488406252619980437079562132,1346017634504043078933890984051776133083551244655794514850584470,29856826164950110498593756398720919,36997413008231601166673140751898523,2504638410930206119524807686988434405169054,8377999082247819603424681282554204787627254440714130078078328595389389829246239904433401827006373,679527388342963354296025753941142127647600766101395368,231048002779077562873827463346218121509432768362391643557506886861494123527007144762367337069385650,1041729107541934894618547,6448046857969598957608736315014064979041818765777245231191902242357842610591678,212692057483891332376265336474334894016,1742373334908651885628779419855489107728321,317876188748829664215520444113618378507552200642,6448046857969598957608736315014066227910789753215409630250052520901029483419611,6448046858859280488836136034900745866688867544013035542843084908363417387964387,4736716620163874957330856627724289185765,8776606111142503948241897831286975894800477334024382018247746929844177886917103849395605166936675965718149481898285048,1048517509358860717889529,2415424210763712664900197061250953437433021700610043,1354809715114555514396263306660080066441049490194266766434211839]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5198428423894028640802735795242337686090732030396367900886904550650859524246813124544641239167420093861501975561221794482458593710414854810705442873339797013982375396393556317327389323570684861889414783498757878732820057570697948100293318114676539711998024523851386004734924346408734835619626040382288673810818045374872374147110729610229483037648160722597178603783108933538280674071118014661707624550535224834738271125639802771357713466345168686984538475771283730839830106184233261359237519547450227839935225980726035728880263888359427610312430762384658552128586687440448021534703857333456314063052219787244154471527757517903618273934990788632420660268444154659556614899601797449933182309826482551326939335562189994484390579796618979933896775434536887264457376830274807197293090326917140409792324712978630855754208733041756237454232831990040391288092818459980113796229710288274224051484064589810195462310353805949874436480530614754885757880387694984522540140683052657119683315898457033343880021658045937074882857699633883020913998457017171196565643088551708092489953248618242184184208341427304242118504943357953855679296208944420010085983666485302118491184448107103303535895937154108204890180525042045863126494939036285285360921007996038336550517821108823292189366378887166882556352916641290973588728270146087680373922639458681310826665492806583864333322329330139307135199955835598423692490417984326940900010473446003164830993169375261195391719690782462704721868435974580354954700859898111464327923273814996466602105463956601321681637786621190263181547949569410331917205025962067454008512885948042832129725882743664108067296844087300436217397266195643019933217024790922737258505139598645247734588886797956592410334934810169871140803239509709240863754219141956750263334272241797960374277178467052371113879476299602213393027938697703666430792129923587797763494103096601725220776602635154450942695658643621143162655885458483154865682458779019913208850724337756459246622033960788892055426107795664756120902114810127058141529481761077596099599865207763058713599512616694121186332212856291437519938044390600728621588535342653603533298226060180573957133916918874497528202020500994283988767269599768838094475089524615432566222839242527125536384053713944746812207317508787418443802161767451796103968929979609622557496505127392836027381062663314574532080420763176974454090624842275421373637649011390579510869126300850375908198532257603223813284336850860903803849517466763511670658827930292425407956671720538630477699658677861986907407326566272986596869567136349907537336287717082460566158154093159847269249953245791522129692652037760010640981033688695474719568353292031807036151563394263258302806282622387672832524600868371736222885689609887649798882909061780579487695689920743114736528108704494000318412380412980774048625893088339989782629992252891843869451837084246546626785323776750445833999955090898870521329757891273183507889888537374589922924161271785503405722384226621028224510412781997426107456546117180714646009956833718985104711889919754398727261085370329510872996212718388482547360495914022034908985770678155750807211090442182047765405771542360563832881070981408400318439884058220641987038862581958694893976822301225825903674479911882648433477335741663377627253285355027971705884689495236719543759645556087258894574954264844030431698623943532699148107889221984001432873587441966902963098640)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [93319692904503988755232878982856413490556763483942580869991095645345805,294817087559744044396636871868980779003093817372,8507248038050211569595914382,11319144038448095345706671778823584005015008737140148907186079570066,1354810824476681998249876686641926335858660657643872294492018972,65252272841234244872074148288798,38803199172519208186006181361863183881869599,38803245693227757678421519348375142498998568,4736716620114357355759441416728324380971,420225425039074410423675788173659984332953009314770015320639782177011371611885207132471,8507248038050141200851736889,28665399042907128257733586350201393546063940110970537254241998833088873323434657569761136843072,6261846796260343449221041869068716594706911082509810768351967582642862058215756,38803245693227757678420338630653635521321294,15758914006364222564610525980416832397005072943448385437707770004609805150813192705366566025507812635941201,70507841221856861517422523475413338310442777515888929487794515530739894536104698035794813371872075307031993633623104395705,37212347230356599942544404846900692026563002,4736716620441173526130781809301693176251,1911392105118822370674464859295840800692722549053915927945197919555359689007861722141363186773702842831,323800251539077086129167270467235801226645893452309590183346737883463034438265293045200171441711997143164865808749706193318656099418741247]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 401810970463723750033456210372940675562789017955627940242566372361826644453283547100651927314675773286637633551613687036725443097704072361565156194351792818696949561012245596766078783622497043904303261164607655855868184591877379312882694578133535377806269530854788987003858590430988287183905613814608047484585353172446909980113401459906608841793450341298957491767294378630563260968890878146699393734731242384170212287620053157290210511979777943778235795286207894272815074965300874032783414188319662453062460803105977237419502479470882422533151919906882301778017432014890426333168682512860236640575445033487380709867083160895271266050216352971903960352129123387478597518008917324593700024065907483659787876986222316557809835984731565293796838724347322897254244017912485268808662509577954031832935692996853551479821668179210307666105671868032853719932601470912109685357302544588994946839398281243769370299517902600265668570861878502953657303241225633458817310066837693543097787589881095969023687626041943764852606666394692547461639747632936986563078125914947921596714360165691576821529149094153331655740121309159153062723205308381425524668801268862158877212414399164444041087882252889134766218380348660486307982542348781321797222383715860707764281856033422846550469318761668758801348228835177569251759883272402446881832255818506259206768134895566726540570410858364393577724705912047119481801051011294949351996904350473679557397072651785148003404314151750425030970226774110004578268090300924112368434026119958052984913702369284147211048109749188802281324305685466307977412837510126846631523158019700737041356971492293557016674856486219954119056677309031511208496362601925629964986485726079850875345391059577230996186730124373231347587131834550363736824192955403801613916593333508244142758310558743333934004802542179822940292939072834846560514624325403401184770632856880778486817324462797879079796771645060483456014747779811213815966891980432047195203729183271422355457601829613673970331907670839812260295959077710773351965951748119251599913608041340218975593645754718779596630225555658088703086680616822623786419428997158423924163267750554771540247516343438473757677155324240249880097222621023830907038979145434788916241620642074977386279405050374411406792903581392141186160204344522976124363193036863949604385300842435916102402834654380981951725736198983286731269447107331779701145433756842166637525141276373818807370413902573660591501994060480366072390287580672032165506120954612244117554326257814021985513026284661444023251373675977602132955059843605660992850567462111901150079823812572065824362472190628298647643465931705991910988329596370061544234081612310339833778987542650842602302491362241898249109690498856461707338501035338878356572769810523371821957152478150897439037340025066911386314245986605173)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6204221477909498027103276808908861706629038864019100899912,70517921975271721767954946731435002256807953381960718577797735887265973523505718119141384689616566430346908861937056062033,212692057483966287548076965351876729427,1480962033854423930632692080680104357894744,96069906937343759974831766426200104487640619433781872734570583639038634,29856974723800044138110248872811179,37484279947431151083997409745246892,66797440565925106888756683446973,4646863663891627600460940204167673256639,220641808556107092805991464145012636570863233860619417362956059591628157444617007367529666374114009,567245862637950685594807562069449435,315253780724635801917958612350023080888875745694570671288754226805631545521592393757293908944749492056474527419439865,304843548511081834755642163931322702134875953915,11242179540122706946553000637068133208576955913451540676089668016894,1208826540803733256312108093127066787289858,8377999067825263355546341619162994786223331815839885989855302593199590585298778697075714273942285,1323520501884420503454987509290565814939114014379629641004587825,1057562725047091318994257201818941494549239161135562162876766031176482403088130557205439746560157723298999165885235,129132567350,4565791277115548464904764070712,315253780724635801917958612350023080888875745694570671288754226805631544897100744148799195216614255937471301074131872,3477185237557625711061490829591367420100450039265642760466871031723450074204325609501465516,37403011669403698552559447717485486,2604337348567827428574917052485071349235388896385970,38390557897395606123904250515674987313628494666688381715815432614856127828250214567752915580424468484698816269165173817462017312791549,174754489395892231787930576217213300134892882518189414063103]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1112448855973272421848604321693329891921408215877615951313140988237049632854797386864577168124292559647962607711965976279283044740954182280914471767347303416379521099522315657051185568937417198414494218967996544575492810830113971863226113439245366593103247985298055551795293731765696861808764243981064745264093506067898895270480938849475034533701816786558922801990811888447569906888633781765195287331630267354435994744499051943123849768972747366309465881683814885729559401336944149968994123885168872396692543582796300595339202230917538602446945109128261695129661927293251242025954375898660305904432599288565052102656102182597106706674661780155680321184916528869445070310336001956582733405415395488907613407060009629139077764728972424214084846713551204954555975190470859270325004692050641384928151069048081050392933283469088925420322759071557439860376650206288028341745464824092820073974472368724240381202547385401269760199271704425314987674628959299752557278977343403533793935687976830453782464302820203803671434459587985326312259320976271905687351839316304491389858116804371773280055539886563812430866610085673984889706295169286261170689053645076716287625394895585659392389093083657847779418013448550903489881667438794307882450823728557001703985985548244255894525748674108287671866811407088534109821024141654876153979066334225936830368352311097206225031789743771454552978401858116685268411334734407175557341876526130544474393025741804994689242923134964790520454155360332185421220319314082567166244705714051663540191025477948929759871897681408965127362028733767460163690189410252138386155998003573133110303200832185449654143631062313511645855558753494130479217283882605970634046176339678002493479037443778030383767723850146198831902976663527459025332934260498862948954065559629516433572186556150835956499450149384898975884320896194141542386992557891500835162129658619075247910492467067796718085279676803090226979328331011215904495723513222095463123608029874155541689762350621458347140981465647941860536356467829708428829158416485382484399550560761273435484321185277415366301963438035160797506101439470655902786103013959025125040754131841882162989159302756518790515599630425455320453517274675327149555609736289351928213941009659171486074704578337514886699908950444097426410341975181971192383286082198780201213934153936415435693023286372205915686532492934608993365026082117814912953158144327538215595336368845173954214940422595421842694423938240838963603361587083821130170727423149595099678355562978246061361850168354687363011083268105737662468362879794897704798328361941408746472544151805673048611518003171770463342135429524832327579552965759824213732757950451889002289377668661260987272609292854240147153293891289111363259239612448259404942288269378685948347372006875372705781511859653450909433828137294288366724326614990481047539910269119353852168047366133802812)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5496763295006520285603437222995,11098592596102721767379225047998277471536388353121795074324923784280,1834172783962,8369173125208409307160059232,1860289496390419925444882877869473797838872915922088675140269697463781344671800676,561646136775523885668700910301060461,315253780724635801917958612350023080888875745694570671292169043712464670928544694411504054987077654357215823794380150,26933814521009166602293879900514237862654170426321336921324701253719407413499725047770954964343,11692714150597724276022901157377090128332255848873737405642943929740,40242836263157024156127160406875533,4736716620163874957330856627724289351054,4646878104967265400450282054610588900758,93308788482253900918738304057689568308968729110424869671976541450509724,4736716620045032713559460121333972999582,329669314529093158654852810641228864929,315253780724635801917958612350023080888875747130174359572732842678980170335925444234902476053006354673839809402871219,305741993521735540893473452034923830711,212692057483891332376265336474334698937,10750195229504924530900638385629647667116219840,8631972766027515341644233426258193818435364828173489249730,307071221517524085315119916800511417797,764496023188172604758424855241888054384705788190436528486361801259405647309,169727697503633617720227627530957760521371822473348095516114,2582558971696766935701996532832918280168191117425555933112903644759136939597813784479660793008576023341310348159428435429,1419776810555780599524035303617598343038834932337953872785461315481661221805312093818471035544538130400810426844343417425282564464115,52086854514274856570616196537557418411946575326514513888970056097138678397451978518752699419692683668548649119461888330763646922847903684925374958598071689620458794156924415]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 32394778799686149894872395618118135758636107072226615810220832231588625999494668122328299302807528115969509061522298520636069224067799136300017070562501767189855182651944130281971715863722414149331455379255707212515282920653493929468513634654184240267887886721058950667582446542269165791225554320931317058266342051923588485504487280809232984518154199055688648519243748497350213311996630004149688842265552908685516338249734906760253780206481615981975194997734538656789288363621478159382959952613426229515107131167555151031263431152895865423085360094670989061760457805290723168245935494170980381473202093187240621510983757675666451985726439493905781105019140112368426641312124253672257933513356011095222390998833747589576330405299900593323046641402397839220976721828418556031477196305758440977246446188339353023513248769701181422173473167629275863238574803820191244692846404806038592969278523150695342543218415879174251892180689963777467115269148404821457464460718875165290386504482425239045860893077432434534820752591982032905157794239432876857534947942550569717175675737676055016078046755894782921565754935741761475375203734029762461258728936091672464848893404065556646251482047409731565158142495237377012035828492027538183076400645422771642859918961133459303693923142605055451062942401119878849983957584429147388355663541180044063975523852434782474137270369172782094286381913610005004186761153291729004806551790588091204113568849011522925270998906399583933657641049908950003348254199976984974090426185777082606193164365859217556918635538700095500931309269591741662829663782272419968378687174904276350562967123863503663532197224183613886990152047147234357548258221755867292354591356833151031924280028895814147051702360720222920176423958890880420579755122600085586663696489752663200612980507232539386783858777935782165710510043986565606524112346705402108878497125747524183628102998028694779497479666180508633949273884239247448891056123189895924579379712689834840685944374593150642950566741411031875033874507407950464081405792631424363477159078289517092707924805856040732323262298469892229405109847783406794478743078787218930741190650613106654481908640884452911044497722460482056324916114183525961986932520232102382108937544267888833910677608027271857459886228177512685280900335510828493156578169953174322856116056385652108366064116932505506993995973526372157005627516322771400025720258548255606225175080892087758171971355989322607341659449080088410593369439980285387160398045026241806834642615573123954345963576827033474817448803946907202759727709507471846092193615607364497526483473028996578141316928665450861254819550533481098640553293958589220658609957945400887070257342444652602531340367474262041609035343862344110363766441371648315404132179596349205704458111802062917355964951305148023485315583863445020522082344802093644162380841206822567398641509733455398112769198745129549423986567810340)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11391528563411892255914323560500115591603672199593694952117357354724,4646337149809901472025286522787135921895,1431755165197554385502824064674778449013023219317429477374861047,52822442217222052957426637820292938907974002170423063765928699480776759526915219199,38483127529862768788813307171633676866317840050606771397969853968806722400224564359064712489024690927098084302797,4565832383102406774290836889550,38944762048520955705412350458699730,212692057483949362586602356141894442963,13609997211006089767500314001567217160038047202532706492379,28204924970241885920125390010103081997119888487110756260941209061872513512993002783919487164387,10750195229504924530900638385899874640948469736,169771786694045369750105389278434753534068485955761668005875,225978901399467791160198382917081767924,11391878473582455595535327835250440345592143999008081997897814286330,11391878473582455595535327835257086972358843691575836664991553724415]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 24518972148405590641939461351991701002045437453777437479677148121293594782628365514443298272676625240401055391840999552762286768292671999723159681026643405740818295212026547386443092918865479499510436166165745422181670158326142139712142655013399649639588010520130707379202093296449823693744518811178309804416680194767965678804118680856773955086565879280336648249750098510778239899118138725726954949180825901666476801808511903193155862859512255192242709189074069713601937831291701606199149369038880469488172700869675970220957172899656739108906536611220568839871478843338620098867462915824976048981278133171455255547651894539615881705440228152069596898490531710501207639272181401621278942922836204936937768354683979053488226411340107131100915728555537897370227187985109709769908458818916010873021541376406965803296585204809587048589037693572773097468804239037546870125530445892386476993916651592487645798766805600614428434767296057903881263454620257126323460395183532233435371261565837465765254727701781777625981665344279897579806287688456884191833395303288929490255229619867256690383517286625539104309875107188368756608025288852176436334744582071155042799951387532696649750763063852314630025505829359800859750596342210897152628966841036703796901254050762769245103979495538725894540771066645597794755265498906501511353679470044901817654366273590022326520617391013390381432898694827809866176997472150222744381552588770071865827800939491235364291111506096015013942760871247323573862990723381292575766113803859265628274246849257953001062054754886848022396757274111662381241074465188114088765855474592174227279461407065608234867210586088389679960242059121160024992491392981940421184397366204238913212607472017704424139843542338718309285099600333070678482299325504520210455050572285630345606128635890730703537287634416939542313003461993940912680917161846880281447424345687386343695016800674424803604837573245529827813693858585032465720946729927215800308847295795124011942474866232805956297657331670057337441586734032541400069140800980784194473601186181597910169991034662713468829543426625207799653531698510449066571937391295703815956723258268144617488580816418463210788425938148018395729510901394187577423746439695649605159071575779385463851104768335133487689920258958299423604591998985874002445690895726703338241725604732423720141302362104213626222184152336768501347930164959874836490912858282497337607178672080338698559491109783583587444865442980006586943561311914647668150723008819471529918573915083494005785263798130647118496052132903365949836122676938660923415301366628028865009038787290431692221008598664542050154444341046266803662058854031046277661523360636527348448414111507470184524668834836887600342416863844108642647702927807582861977684827110140589638971078733536535347205982389871070486401222444180)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11391878473582455595535327835257086728969928447755791577624538292224,231054765738519843322332216131267359363730245625457043135803043741975682010504318254413192494161974,1892800640929954556496545514547342207904384551725739907117282413152155073572712889477666180112081592401,69832018011576303409973513379615675046154500381105030676122124973036512333672420043467892103551369028514972817384705990780,19515472294023466657126766702359612324628188856976515246,578212478032840907416926284342534319,159870749032640238855204407521569370470564790031232320774392,4686868642266279806428824845593292723551180513052670466278464688900063707132817445742389474073776195924340533437671727513083158840,51304459648676218345108079415148789782745612030821010933965108615777485689259663733,11692714150597724276022901162827590174174508533703872494143255093671,69832018011576303430132036645393073432515583099503767616104046877654493517855181025300085932339998123094855955006672183790,2601951122016372241193732952897637280089369167833816790696428755343240592781432908768109722153546442749300084064294580540573045395630925652476,96083089101273797089811574293104744876164711603213912459922071190675967]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 211286499874714633693538520192422985168443556753429472094018545681583209927244801083555045219962299535016553350050759582724501212341893348958283847916290368112825488954955010945499852182949774146300431534934929141586113597004090299296059260301862791049402537502617628568325861253585321871338337662317316121255404093865286035852423738446990001896514705725713302562831800277029540551863757862857185651830787509232727496398004652520983335582161744565137792638567108269427045682032497959334992465632107261247015106273381511275731969709959580471502140561048660604487234387196589776099746185331605194766254661159195738604542102488494448894215651747417518083917614549320251873332305608886189659489397991340516706849150708879705582270157291372294052062507412001966684908416325979451323775809443120039788587879157293525352757773250104378954777872894139732323915808092169539231777802416596386853407964441593834872280691462661607160127717899022619118834176182003246267984650592203163668469879552207176408833549429587071974933902114034103335276188962517906569867591302923758866839481081458014342723160554572382316391238490799360074716281273800219334350886618116255375998706301547143541890574443346695256145734418085186425893852657151315469156487039959420622076036812930493612000759413037817824457420475190639336775164172290498426668170536283766998007440343400698442263232832397401545123762311991901636734167080165363136734389123148269182891919221523931915762510146580292132382527812759036348154294301429406513274970606535875716933032392983148541179470122930184179967863129275573222763702219956674744819514341673595034644116389613540977282741189470304777771992522135763017844828583865213506079470223205975034148269406157282373817627839953236870105264589072931426345182179336218775938424749035167249306379143892067904058870727947422936327470365905622349980064279664732715965833287309348280382752189414438347941567428436506970061714144267398482826504865775634951474828430163055415117342038874232947348808172527165686601850619877675708062620880385621883720392626933241772533148794639216920352181276835245527123617054985963185483054710402037526176466284179604721637109568486656402386555838662417190130889663820502179509743603066459398343235198695467648825637861530769448167627298790942704688239724547158213251357624590575905895561263600574121795086591516185592735399696553832810280272531649977519486462474441046353740957988524635816540156291169767882181351002556255024061594973476814788458708027124737691538338166244029607917056026222939547880854476754645666506142095638797366780754345004880148803841736156835981900455809645425514825770262776015160649003955465070050912358916136249683864699329798247966619390014366608284609180206816615925389261945634037272315583315133906814608)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [572063891550835182415799554895805404670173424732698104237698860934187158610461267496290299290856979512456626272596168397660940,314531921996007860313990024258405293950782066647966124381429226145595111998119718016037043113407161409411629450223711529987305890316919619,27834194867794212872025950076097208488658415708178130428603092123273211372066191529994612745072,4686347399584424574319145052849003910543822542439603989908138050802608746078218826913916592554003229353828205865167016549305918388,6448052028469488886404618823653606154209309555455262168203772134579367830266813,52260373147071270631978766177688007707187783106502588036349534696394921242310757975625689232551892067266951828981577817868064463342912485754998409736102737637454501147419647]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 314966273709273182377574784269674833324014562948758470405733904321516925857183853069211555623429797098393932990431546508917258611850744045981553713644876593847487966438860547293199871266890148586233463326078209560918727831102023185903280830617946597347550578783451133047811051295941136216906289372395353116383854508987566435133436133899423403373579882650059917327459328341229128813577864928716472594668469316859394726461115327049270833265857657189081116594054530248527596035184070251383902833536455526437504091344614773327409311299968849084090858980553324794473220831642018827294185931976292314240104386162859128998971360915335445255316920346133973123418655219653097238782897703751295640601367389823294163121300761695645773335422288027140199998518096599098587618754900672379022121402711505607090189386957062659884690748415980739116808875161752723183332475926776641708017774425342768833922379080086100637737176732129134685443945026373036754432213411115262660338271226987557368024605782699990194098075589425104339635058333794652352792266900835170362873064573348073147393347525127949292492477669697368114103176563708999687332473097824964063360405047467326904943802558999209706942737957193879194639008864257906888837290364125844418414545931750404281320778113044177375619265442118765906258887903085928861442768065051379880261208463093162087671510812351102047989135420185146210815161878730827671546513991619260438036853428109022034512938953423302981621306205640176208378270346893990812991975246929222677030375602650333590082403836344658287169883417219453934739135778278043875719948516741217755734609248666214227411057813993106987397008762089293755441998841757794107509096705295671126673021712037043872362008220200256293455735897915437787931779249500461003244823142296263052097205943759388295603699319482241898855851080211857742261551570116348403360820356646520852752766497412454028694070356174403561523199497477458329776865238992118464932412289817467069849634509091631140896189279965107775183909207806424633977991210555604422802296649132302337565734074615628022482524689373228055849719849000895115891902871302330644697078511201656029021344847123754705292972476403458855627301221019904385327567758393598027511340292771876726235745387821285654071780317613697848348673271526045176724709974100619265118464134156297528127440188225454167559264741565151988607062635737373686822672542374991246586805279995947948059800288251601984010115885624607020074481591096990041623344403120909170090248386447997796332131933997215973753304979650048918798215915566510674850640330146920926601788220209688230380349976874103620602662643327429788411851400268095960816224326211025899889186127883918573924239780714201202840649229528149041741400252833339966572339400108)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [69832018011576303409973513379615675046154500383819239118851175846703724098457650595151335784718096696893481223267905807628,11391878473582455595535327835250440345592144000336355664196518552850,2967432401262328474184094277154920304846133,2967432401262328474184832146917868686910774,3486306342124979222027206403391,69832018011576303409973513379615675046154500383819239118851175846703724098456312479656703943787049405796492554588917966299,52822442217222052957426637820292938907974002170423063617375894766531126539020314078,38390557897395606086964418584533472943641199328073968699200033318368165859311975324466884947559065036504163902618274598396940660090367]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 585220053907965775852361173050982367005509805690778888234074657645738288118993752189938651935112751170331092907606111084377708190952436508018744363428816470195740755356582251633930443046375652297180387547426077569510535545288706021568290417350410116785067030878590840225187659203974784749039343236035041439106632058001324519902168470478630945914470965185554007965504804570317743810782686299231067011686330400900486669692700647856572272772586300847581852425631602341216864999567876688054797688403994210760669401251664640582759645047916685064228576230813214203874191487422165187466022043853058054723745420389083789868996307274965740891059555333616885752374304905212117567114973450602223492577154363537219633382742595828454362827642382339601520477968112745434426767113856890870490116029995424785528199044015534656931988729383734897715722332855336516054883893298369766951030091083391526246590103066574644499755352016735785284576263702190027985993244928758048396207693199913272536266527898451946801887804466211068010766760490512113996989027909052633983715078934969949079891609467391336636065570729021232717626065390016965550305084848789465334480965678111592158292848574221437587638535078948140524758347567869128085861503287950416033200531305472371330201200850699431004666552244145957548970715072957274231759872823629084915617140152816442187412834709651664671301140577332543785850559853235518965531191278211871913475266233202039297634534425700007559935436132955910667969240919896698551070017525174768306356726935086616133135717913206274187846002971086712205226310982690628616631409684313519453364444527024251248159419481356088342648513162310065403326824729833563295225564013884889933741104440046003929593577632279445103225973414867409639135155847281344746459009535125004671764963445840698406820055922074021039013603119035261216184540593502120158583510062376521146435084067863298722338005267653892888529016569314474929451320558469850181291830273638000216277561968195196457833870814530748587810488878542632506979296159270206999885597310751655257755560834803403616642706381543010278074907078708768863967307611782590962870388621149394845152821486471462963490423139797383659854575462868224041092350862244533952744615649936602357349133830111257974582983185457905298952461556580777822318378723239524357428911373521416227147971150894642226605506191459742735616606662131500809902964350077921829369942388317605307870497450855469888537320207875281299687814917381553921670805594363821279685396688240126824699760247887438973882221174560450232714425959434652100955006376538426581958522418698017128337582191360764370296046250784265780390083067187347756509055422337063922436104371074389674028073692549492636541866617836882798749947646980478789027134041017143148351623856536413562473672)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38803245693227757678421519438447135046411955,4736718648513749867438674265843366766287,24086198779155688579583142302613538644418209488,90302754428866383872343493654954384122074812488759678319202410894042834,7879799745257247265131701974,7880733741073656192465741527,65442650848543003074790019933915,4753999269073820604871717431005,291119349327285688964126331931430332162,367552068663488640325878106104172783369,2689760660464478675439293703128309033379598,8615833542823565050775152400,2967430405310508553880243159746167185712958,5387824571549370783819202307937,37451935252220782390681783303222225108707170,93308788482253876326973921725379294339868777807807188357676625932953446,7871414958709310950802923951620280750800782463153710901106,29856974723800339592255804840257396,7879800040531506121725290357,7879800040531506121725290359,25963385847162776283964542435731322,171016477228976841759141004967805972134373533788027,40242836263157024156074383848744829,212692057483891332671521334645841373054,212692057483891332671521334645841373060,6140626952840026411431443817756061230668761452804456636063936225303884279687045,4391782523769368449924198087377937344392,744509495828432681758823716591229489001815054159931997962664214378582222732,4736724327786591513478630894235364534157,65252272841234244744532410279823,578198365717096877491838188718499728,554506273035526762797588609878534034,2497266305552106176286262426895249170311631159273366,367550121552175152984178522314863159192,766340221607808317679309904357521815737486264667088794,94845505442280825262159164609305890333497067824256877472347954098579359,8451637450077652281172535208,559878120757253355600389289494292396,164308793274417983108749858170824720846500748971883586758583,10842279951437091949108719826500550165024712126212305355825792264136,11538328379183962104940271790722309428632409397375309638022253881301,570896480361783624690214555511236568,3644650234838350151290476472281,212692057483930019773488526476635318239,1631358829650352800327723979126577397204865651989161952,38803182552382542878616891704591982960977889,93547211872569670890836688254113813581181820348387,766338759793916995195297587308010089597206027119503332,413067246124995847728864747695917221481085067714496225904301287403,40242836246230734317731287641008108,44866987936865858280562978798577645,2967424424514961720571480360585925724612590,93308788482253900846902575579601028073421212212754126257502580870588403,8139015388070264475055178033993086860251595585394944312529518431739297229534885748672302703872456612914067492915226616,779403795321929218651279054497833134956040803171151390066476973978598615033,729821649541892594077986461940334980861099021162420886536026488048017582074,769554922420028623690581128260713281212206206925628921853569227310221076475,4039055158717227979160998533204979596014782627798466266143012142948953613618227196,87903319175489535494079954305733839508978778827564826028625747444344829,33087962114915486413003502207914865178924643838574348381096542687396298781349659125758,32845128503387270279138569469561925315594342983692830940940066136178935745699008063487]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9944666602981953037241768230126573580507140208026581247235547496314758663235870845921341010989666942575452159585008982027754807827221796995048784513417703023607955175264492626241545938936769817455151901380946257836714607025504070707730729221336507605801514508521187596931758180643789842744585892780758884693369271022246974833565924454140545531995054225211050455877247257123537443181303997862063119571845120036406842057150273537701969271067607271282196180250534833836533727485744515812928991917376223710987880801745273750479113594432991384012175596379152055976654913622013418198145479235616930048601220206754903053977335501236693631217102593687164991091232302823037264025440323161763223431266277829743672801757712109614985878878349990655623866052867486354983661252808062632540068707841693436963762028824901221631058764723782229181020302032625289156271026561591004271501440369118635770974692382215707309680616163222758239446236770527454305615831586106571967588373731435392551541444303472900320129457751441497083501552620230104891992381484915140453652190156085583765715019923309754085758192276361968498262421190077770343815167203978028787968282766845552601870335047381530069838801358809902661001792055765029032495596054302396449805679437163523484634678782624271250422670858926215410008347395275893325015563257481258127209263589330930190871201538525743863192467320578771846487404386646624083055501926870031358344073468100313024831096495944145220477166613342249591344839549086307837751244153100106666193920362178250096897211023634139627396497575882923993740077762523908950604744697966020595260166693278703412872127823608166644686146683343131276023555560941203327175286251840920253725782274641820359596695240646124732817969665337455264957515477903671058525859652408516386515365131742584749852880195438435298076774647294936380945279049730791521361240514075203268609788647205739832720502933940610308812483263399121040771787855267012614070244712358077868961742594847575130833732378339004405393871383701320066991306170534867557975263428303635162922646731980953282720693051339393242937546926659876517888678072809218202038145434262043733326339395727218821611629193380893781326743650363854937884879242248552590494792119460242401774456172028731702193883038736684413520266137901222683252646007730781329430819363103327895187687625729888038477567376819838545075617524118525770459639714786689772452722766390881070675367908996420848862762840075324336106367357788440510493420826119297476657677610042195806116785556665761993283886703983345862647728943734829236990193361039541180202108994386319623304030858678516137106476730917574136045111216563298166527820264283658695278274467588164413823743719816942323260588652224614040080347273456464207829158910621736866564911063667313534880834525399866309606612470546127841653828211528878871561575919299779538450894905086279689462305415033432896600620701779219231138529507711501107567630407078113207174389135333431152217395521407444240327283985601124873025033797909957737980434740689599004727970532145447484751553328566373168031662034058662344361401425716457373966276502760298504835026833382927050613149842225586036581543612754679183873073)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [33512920935089864647267134500032509939752670334617003901370376652026684093738298484736,4061287239850792688682324162326647674322610464854269254438587999078472934509094913,10878481051698158482036129148516811876134332315256244112819461662722,4090930014695545634710758334488871778733047580928673238832689140584498695696918531,4157626258096239763274735221853876013656531092096082203719416708973056658369521668,762066608474108151455658260018115381038027734546702967016524434345597970443,51141424387030171457329172202032342642389182065920357162852466388317860520578361358,3432042894029600791767860554281758250846842574606157435369450814943591243149675209429198866,48310539389355510216651982969413629573220309105584924792069214882086805105042106388,6365708471872210244475376255495747988302986183405447305354281235409136148129813,4736712725574765744552140082931889711133,306806253586194191758377728102116580094192822306,27585315107403574456169878897960995,6242849767371359821893252706178625688558096429158594588550768953229819225679922,35992595757355279197165471778961212500453428,1038482426398829167847479,536106215588545913548920349832357945,90302754428866531003888038193299543229314005068053096395323525006731322,25963385923326578695254068902144059,40242836260739172318684542603274300,291121621600943313329644225852143151165,32453915548341516769867291525785663,11419337386788046385995905067534283300813940800,1017130307735757432601322775720654989348497633050630237057830550949476809670285380887352710048768695451933254723650,126764632968600561731,27423036036832064224478404014090310,4536115777825319220749055141960,2836708798854504455778662081439691494762570,4393627330597469938162397496445734332491,25963385923326578695254068902144076,21332309920431256973990345130720683941125291878388377678,4912455596463262281318677260368,3010980567886529650049082850984933853374546,40242836246231619959664596085024884,20048242619462265104510828434036261984373006545618839669,2582558973650791053825439656282410299966068672050827494047945186018242781837966850187515151770366067328690588001809574009,294816733640162257066179463830222065960216537211,294816733640162257066179463830222065960216537216,1774681916836256220650508665961207232984104683777877606411213013327337233175277111924944686501213265899499547707178339165665658775724,418950548592122317772798422166006593811071432071186012866888877685157004939024629082288,64571149525287041417598193477816,5979603578744340788427595261980364000493819855900551774565143635433910909905083,35977523641029924589416978703783980343339197,20188286995131382403661185027113827189629085083429349568,1041729053478947349440710,212692057483930019773488526476635515080,130748342543648562603184452331772614847962793890683072942414212688538426652592346766125659944412067729971980502,362234832429248399612668788736179448024,2967424424514961720572660952206643135916250,1020286748967005464459581789232134322258320442654490958101117112048322045506764606262158127203621273106217005328603,1020405772382386171841974443521493830497333883206103089530689113585165288093549832540135882389389519838195944106204,8332331480971324890057453777473798918215581948139178763589870640562135574742433235012612980170046102705687727020550365,1027320322097806606958611303676053536706620525570567103540027135822413273752679448786776161684196476044053779163359,315253780724700754515481768672129368131817995018027404272031617995862997206120106742462453110441585088666117494384864,8332331480971324891151079139865304880401833061697989446266455356008741792955340316289072419831395720292319948697610465,564774613714610943359087598909565665539649932623007443093097274771175877728724584454459456563184985247609876134088252120475874,68470284677428910201676275089177711862860319448416209719744979385882269592507493517418772194410113602057442399457841883363,2967432401262328458466435182585465026750693,40242836246231619887554211526125799,4558137662461389032,28558900489821163078019505707657450,2582558971696161420705753609051602060855636235493286192042145796063048294538057267431974658618234193711745296311722813677,69610105912678613443926242170608557954653124573260491920019602638360821852115366919774255507368147365014354138724506380534,1037271408925626100938181839824221936428690056311096563870159690320622730418288804824892248930192308949151482226944,8497327381973826746106079952497814573025544962182919856483146762933033073943663565246866803298953069832959742273759497,244591987919657472651088220817162938634,112491940957224730453653995305130735501841327051984960610248975,24309206231140994731761874490338382261711120657,1037271408925630202033290807971580134870365901851156601062842615093941028738175823486765747760048353036358400452882,93547390332982419612670688378171710177963742701845,3451289536471875294773164950265154197194432654619684434199769626323231,1037271408925631569064993797354032867684257850364509946793736923351713794844804829707390247370000367732094039861540,4671475706137010574766596933116847558710262257050193219206078681932736525358275961743506326703794562022111926358497502141521963317,680954402708971955835399797877287479886735589330480951878153050118094540314859028115200503682196812602367652682377527,334986226650931677965757479439770069305,315253780724629079675995313604931892194291532652989037114519750495977575016841800754729452876300512825528860610242878,3451289536471948866532844141288970811840432897816233998810064006293829,4391782442619921782219608433753717844295,4333295112612308054594315580825606924616,212692057483949362586656416933098826058,1742373334908037798454028593028959816231243,2967424424514961720572661024264237173844300,129500679296549963700868165764728279552169462536575528011100964359911940608000211030535569851520159356486265166,42188659967862248089618601730746703,48310539389355833782088526813743090549381434473831884067770709221428182046075890009,11172657776633449271665481627209437078937020564538356138434569021794,28558900526089675536214732529707365,27720756735660915057731088070117339975768260504808989457386859419517692264,217843060050510964794848946948138450094814152341373197024674529574168084893031094418516330,274537665989718660964298880234520007743703799946901352245066517296600334020297676483045748,20185907670287401728134339088307980047817323299496634838,68632568351397369046824758913113024270620376469333577660372260255840479202932185992229238961533463006,45615444409196395573626236898727848329907825650989834379859812308779612329591478625668849483453115306974281190962220736031214,323797380039548659308484291094008689116594429421870564085077597416027728943876792233986464336787270279355735600853644365916262285879388671]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1024548606539002219318732573416498417077690840711106611000050629660945522364124219815360711411661298584529252526861691721449495746117094565033815478767892619527645292214740058882813142352073835083109242015135621935201601292417551382824928209675107512958324433085921268533738071753331499824062625216984435947583814498922683531065899433098307860071702923231030514749957320615171738551536856841215959000976166456083876420872721365751747146061387713827742455588625532225850939145163068431015647041002445626692726685123361339824695639050648052834546696409804433334038155733382440727726006911370283579531209307968374926050809501556690597679460407604098695905416369140648397259213919972000877747258498396467582043383651707309124493376464474980349439041958857325825963518603014306302410970271315817186957347467444333926828117373653037618067710353095854961326961097507159371906266408888239401515781734751432048158137301933072857932777200567085501495312996553490398915005682917437173429462420196450120366169680394517919020183055379859682649159957497700778997347317664545938616972329883371730918761568319620920708272348067323271158830051500481657331055675368386070724068160535699306536377404327053746195166107712477952667359823704268401133203284413176703031041229928325479398018028276999031275172639679746008493422163464658112339959135501568781929853976571921513309882037502053051179658529989774274265893437812251517837907840294871509645309218772606659669271590036949520567658662607903803505108879527112684539481884724475243018377578664128373768339981238222097670668077490202051157314050631418946265963317501367550396885085539165079826075372926823234189180264367180741972291540907124726256195447380234616954414350006512122873901767944056757013672975701404795867911734214896556624849329844154553046419495157090382174439606315650733240470159202212257659704938880726191544261359858443581931435913667435275651909742098512186608036001023883690492386310929661638847581369973684189963262270511462950418260060638150154287363441168065443660339616380634836304955085283255071576713089774102852918280361329359900185169576414305863183532279688529819203083701699335603444759400705142126607285087595147820499746448216046540481768747119356841449851358359711494391345045539118817154783746148580138922541351391708915211858703494466556738265966779473716440861418641126886289873703943907774194386369409534533457388115908440232122592527477537804389920488237901023806237204095397617646080244728956620790322915367778022942292927213237450874665580838408225159271747343921197808642084932153623626133339957060976824110718830110210237047087588233138498195852642494296884956580491040065720857736213863018135852405085593398172701091683025518671793572605622323752635712293272139967794661716197288207017587489741032738847465296005869013418607717898534290102192475573004981342810523750809371564878919957106099496246029601744948646772717827781445049823713279329979174897746373751303752799658807024532133088609335006165475976685682430961720916490336291229728551448832011506445778333987556450053465652656635383512969699202476389608384071529832775348865845260446743565426561280839713302812890324608418960344633280385947285209697142581838458744325669674964686)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [553389060432508554559045049922702333785661282459349162087455565545049501134464875246956266626279699528271916460041083344235087,3005544026357473582090368649492814261758619,578212478047348017252301833633573737,82974010011637527875978525131122809160338957697024326107142778079158761111912363400951640414921373666444795030509,21156343299518892735470456023004113448308104473987140739769495955014123332457597564758048578160480145407513137791492427983856,128549982800366812580517332241242057532966042247302398711517237153932221694323834170454511522719152429584921291285001377170610556408278306849873894034987025376324622759029564815090469512288359902456831]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 16812198771580590367724945161563044528520940584450272203824240208777766143402487857622536593039666948586991588313502495237347528025481504662794791114307122874399943141541723213290487718645677467536383375320291979767219703100041802360959948667047439213116418686569222367197291962724425801953255523905583056121180648986745406426406425556208455334578668605470141887132137780352007769718049550220179908770528406032649368818746252933194079834201778512138597590581664705839597755127372752801740103010480094953628897374676352178786327068701015805587748425198321971277520253206277279963074385877479631593077066144911904673566337741914315155881368622211942592096485021240277877031273619249558375694630446580699612951502684139510637208929089392357856695784430990000681611972876419581419734083999577818691715068355812070098776923551394238860715061302186336008254211036519476573365866755993110190123827948544775924675578876355249073220785676402652863504591173989245079127179605015777895563104612189131966626412683030135506383268974948972934717444362571538979263441370136957714228881381541234842542725993818127665714444167315353635279897097949219845490844122867074472281577026852874996997125586486469185706003043164164657744790246075442359065001935204112797830334709425664995066091288308194310365014574522560879967079752965453036843290053099335865193704779872070711964023059633508380821735085423888158521949553855329878365025648488142970055467362584221360604585719561129293846966557559170656135349312362427310723480443032879719052611924516466378613220201710840722032109247528647533548150795365031566102255788874730990784154471169090168936285924512665619658581438816814160262587912227062850595012322654933428247910172586671313014428984883272683208811270320091660119815650770059230590649463374887340039611745922159529248105511408890858206998758720820303566637732094169427689665229871721040418706162796118476278670851054553219048163101545510154915269484514761742571148184667000266009157738932705442117329940312682186455330977821809981749025618420904708775781439690437060655289159353342624364759071805372223385957622588668174825787552118755899785268810212422983849454220954760716749053614766933039001506776769021238458573461511726007536332113020910770370661711425689561754694065052437433385575091585165975404642896856052229185319389117267275949559039303796095909713690180954917762799435444278319007120297024128321341776395869269531792331232584286345234386477267073166456687578173254755444746319080182212784331044316274235963256334184729177562576899466257146069620658180075383931236602152699863962678180270368000183236823888544014940000080709360524960951976380405350286934243952727770357229840799683882837820294834930094953597609277997998109216814301703262729579817866003067470918964053881230309610213)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [44948355254933632840597505428598065,40242836263157024156127160138378546,570911791224741243513593725497486662,4671479011416854524055347376293331216769998865102489397299213558258225397046895571647638845734060711889963994565198052278786960712,40242836246230734317731287372574038,993231538413450905674294972757121159702952579691067113190569120056270997537437005590392865532947980243374518152535,8139015388070264474234591856832595516149405016533625881673888999838737369437435197884253846940653832238990656761081199,1037271408925628014782566024959655762368138784229791247893411721881504602967569413533766548384125129523181377400181,11419337386788046475119125415344358490304687482,2582558971696161420705753609051602060855636235493286192042145796063048294538369494202295626973059204426272166674899774843,70296016036545044790455069392536221151437974253356319673690124680493510046449256414641948429165189309834990384603725933950,21156323096134954358421533565350724082529372041161000485209258361349129215854300400808456078602215349350125459057372450368897,8139015388070264474234591856832595516149405016533625881673888999838737370552510569435880149125347643827441090099785093,21156323096134954358421533565350724082529372041161000485344074551538555210726079649172420145185928578498871936437930430672262,21156323096134954358421533565350724082529372041161000485209258361349251827471287746377761735107503479756803977725502659079559,21156323096134954358421533565350724082529372041161000485344071259725947017276014064642622451425232995044784968402151623732616,21156323096134954358421533565350724082529372041161000485344074551538530681817593512351968612296824261777617732453274738601353,21156323096134954358421533565350724082529372041161000485209258361349129215854301025240216654727114375302493147781082462137738,21156323096134954358421533565350724082529372041161000485209258361349251833459060311410626058299319956325709084134591688715659,173312598803537546104189202967353131684080615761190915976269848177871415256223183054893051059109352936661662006090791424750628236,173312598803537546104189202967353131684080615761190915976490704060968712659825117606624794072992800592010575772068810065432391053,1419776809398579577685517950708556854755988404315675983670365590695790371564810945650359561961772363083995634813875171464938942213518,2582558971696161420705753609051602060855636235493286192042145796063048294538369494202295626973059204426272166674899774863,2582558971696161420705753609051602060855636235493286192042145796063048294538369477865418701340108151704014276902946712976,2582558971696161420705753609051602060855636235493286192042145796063048294538101868923036333862409723084742496564874947985,2582558971696161420705753609051602060855636235493286192042145796063048294538369494202295383534616687628254951278521724306,21156323096134954358421533565350724082529372041161000485209258361349251827471287746377761735107503479756803977725502659079572,21156323096134954358421533565350724082529372041161000485411462898067469807107558256977555932212313800444938835104280776650133,8302516789339826769696780614553244066781148452013678443756530184456450624192463053831346659765555073741205012882763158,2582558971696161420705753609051602060855636235493507088393139886401545036846218709478387022633390186762559900183079005591,1067908091885148983691006607761707133047464440596079474393076397002382921460072233817014311616359997103928573537688,8248602217803986619543776344503619172306911052930229331549404413603282752556894155719590058544898787274363566261644697,557337734065720646620878550600571628950074417753408165817334293147754097130709863601008104975081287031062283617122580519038362,8139963673291960269603020363808069983515987257756835298764975738969809517783192888523413354040554780150891724880850331,21156323096134954358421533565350724082529372041164619319510938306365799391961816384633996247006993898773346360287990854561180,5497683158753061376552053791021731964933445857673430113735875286497260076866675210945638483134109226203809830834414923166,5568291553857000283300457830881189320872148750446104194164838628277668410281198212361292848262862995032135308193044737442,8304979715340552019698201224413019431679105439805448794438220403327460337925936844164440814759957174219149415219834275,993532151864045956327464826273510194842456667057327378134019653300627120428773262870590838515244734821044767010212,2582558971696161420705753609051602060855636235493286192042145796063048294538101868923036333862409723084742496564874948005,2582558971696161420705753609051602060855636235493727944276234572972249613898086465980432357353948450610080017898813894054,4626778324124824783103427715845206133463112033000150803814169627555540489213123421681742785818889345701095462293845667695273553323,21156323096134954358421533565350724082529372041161000485209258361349129149993189590152793758326350221480193783644662402231724,21156323096134954358421533565350724082529372041162810068116580556235175633204564482608093880348569158021136415986670421257645,2582558971696161420705753609051602060855636235493507088393139886278936413745423145760901903953034660968120872374468980142,557336846417325054246050856104682893561048309564371258081027259920247649461836122764114936939439335215752886011168656963251632,68024196096341097799216536461325536765267304562866299185622153176617077008794738286050569508638611312422105191998556319153,1006909450415525710393523307752822258550388554855909168117568382674474582899711796568188897708821630573747103706546,315253780724629079675995313604931892194291532652989037114519750495977575016852693778317219069607928318751352931069363,2582558971696161420705753609051602060855636235493286192058601444262645659977708915199505948856660478706656399290473229748,315253780724629079675995313604931892194291532652989037114519750495988901699197943851701894064287055994639492334071221,21156323096134954358421533565350724082529372041161000485344074550534120841375876789596215284802307191326811760205817553464758,315253780724629079675995313604931892194291532653016002001115390006231898028950396828330818277720070545076925969313207,2582558971696161420705753609051602060855636235493286192042145796063141082719829556033141916174644398706801319671939313080,66674814059071606572929776491172622468295925895443463222672498686678936530431201488565958623973108792412363821984574975417,66674814059071606572929776491172622468295925895443463222672498686678936530431201488565958623973108792412363821984574975418,570245987636661848590464084600582393768830925626871637742490478664046289829679286378532652910427587635873337269618538342100411,21156323096134954358421533565350724082529372041161000485344074550735061659688099132844444581650195674665042744863364411927997,315253780724629079675995313604931892194291532652989037114519750495988902189819782737084029385759303192258858859998654,2582558971696161420705753609051602060855636235493286192042145796063048294538101868923036333862408514158922881935700241856,21156323096134954358421533565350724082529372041161000485209258361349251827471287746377761735107503478547878158110873484373441,173312598803537546104189202967353131684080615761220561465433404389692775873325833021790618357174059502558850523066886039644777922,1057713123566095013480543836468487257170535791270207962948373183967930142199402381599298283451941394523284001893827,8248602217803986619543776344503619172306911052930229331549404413603282752556894155054489282821953210732285302090608069,362233777743949010906398364196523879881,38268560430854512201887812554370344660685446926537133416255184278552485975831144909212507793983479660205963558909443310655634701135308,313497377934398113853905913216550453163363579856841232487555080188190325252820641095873739342659004199071210269777150152164648330056543706,69610105912678613461845841413819312240925663167455952492397328050659900248032786846425051119335598058389015166608478416347,313497427842452608028573385628005812540601044848141385090938761086604266114752939263033096225303287431169779931171285087664547665490849269,125390729776695755552061574720346939754262018075985968237363205159730574814049646254474096604346814126180380152,62203827043572182685452450949668679564693084173103976537495205891746275622647839522482404781921893176348488638327279583857799991606171669523639502723244010797903359]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8573748030324950871875083359167766648395864221942061231448101231113670313130417874624800057083697014854514837910652046260002609909170243361206785755776878183927614705058917551053169498606924465678534143826944779323112539325576323454663167324085171482472511921115353833038954028711709530904343102585163715964451091337092722524917350527876225458045187866392998982617182883571939287156245970331350195911126325890215499458702288559701522496617627606761498268972201422051865025900810342928737575759069626640326898307197322403589875669014185022223016885028237518461079149361471763062190669448099579610899455324571733685972798613765291848572582763909360006962485077354621248090812453421627023773142339145820809446000865883234873393387241974219836462281300769730248110859381663160646448636064548261327488756720240622331539703093592292237823234949453788758305385181710124190283702761953919942726031009993602899030407482049856338206386678670193598761777790002122641585684012567304256737431240899179727393496833744445210770596521015878164273431729546895438953365679377851785690867779298569362487630738869947527305893270726995903458669812418914278029703754575884790989766440351202733400130577129952486322718944440331362479827813593479336453974659922187312426830331242495987723860870434519449250118555510818118173854000405072363453879750580481190796012047601742976325880679285138952938266977291609252408156328812651642100156321796759106955804571493891995440033877436603792075364705239248586117474310801479760519512863936614800810594787522252222482676694632977501909450526058348712414371652489742277975560248346448415983595590655716312901013147016030068653724936908173897060164051444749418112320080928408475111559290650187467794820810034435209310346215595035084951768089703333782818112070032645370398736956604579385888899130745334982289706329588018227609805810892269209432560452215408993630272765822269826627721981953574202045362099951706238066752995458956390992507482510866789171136323394515528130489047857961695130556530093444012160143518038264011584119223874661943063446788423308753331912635360229588828641762112633502168801308441555933119919478618207544588533603622395758130696455779115979213948578068518734465021334519922526173425770306525155547973461338782645897083195746716432636801308163184075310084703895615302083725376392168044462544981473126105665031851767032183386426710780026619201232746512485299690273206996209501696569341256314235612547765826417424544825817776546030128162926609040690448640929767692181812239218263338031376735344798415079670228193435506509931167221155319996181119460049463362062736035033913678920286679464458078308120782416127257674110999795329891599651775227469561074521764588689372445103935248442699379670050744778569614697712705369836777323198664930783781136761301459103262770470978473242959257347166622503082526156646787869685192404567600780793191692198574985113701430972220056157579270082249971642073927283102456529757550742124839683219481611589977234330777019017348704009578675598043772535574649830524420841636549856962373367763448012516669087540203702653480683986726142565520855028213044353715221)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8305242601711303685599011937404950183724589627390733769005656188846716641024528902717265672119812723202633170277215777,69610105912678613430487227438857295918554898363048473388336420013271331928769518358100303747592313293908420806541129657897,48990583618220242664825588135924555808016478856190274114826122448746309812974890549,8664553383841161742626217620531985200199547973472438282042537084498882517489256246397362716546066575195784732601331254,109484326517523168738676968302784842461948864101646595899895355,121244084278985706259069210541640766565301828575569715965645644538119018254081665721483503060323706884889620028,122858707304642716603243228451933435771622610327944185876756907081047411958847959026364796121713235368224075325,2568159617429996863390846787229764061284403476956305829898989292154188703210529187739666276568064925412257219825633891666072649629423991107140,21156323096134954358421533565350724082529372041164619319510913621788668837053124195480008090906131787151320436355473329991237,316585111627814674844467536591169683551262671152774288307340243436956501386198898289375834302275380527160997627781622510065196342595137102,21156323096134954358421533565350724082529372041162810068116597013289544018199330373627456108844095480807582761858367706214021,8497327381918726769571254377743276504189348895524421037310543792983596902243079092743236142976668848873818851123506918,67572549368250258387302615814173648259538215345604438684052720956238092308946076983544578499993790582021386975514374287079,122895403282498557747429001586258269162675355367770878374736708502477602724865374783293916418562997379208949480,8497327381918726769571254377743276504189348895524421037310544038191863273246301109466342142070198290357423993302134513,4697647403547601098954607749058781447921567151740030007280703641414444289306947707614238552182690414994763506,8497327381918726769571254377743276504189348895524421037310543792983596902421485054331481128108954595055005743171350484,570248257198376977626117305459646203120938984135129427471663593532422735552753694517372250689466250159830042648474344935763949,2568458484455671214446005513570137978232326264743607715413400748114369577382386223909342567714418891712170696701708102644886481688442228027391]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 719955190086242142629175918502620287425748191505795170550118616194858334983385141354496931388184090386873032771118205030802330415460981855665925279282498014350320118085419794959223700333194228122993214998871368889008657043466675762402982700133039259972483069925286724526843550184036269657451167067806748172584347078489937007821292108725046613325954784751642309276095616991925725220216761636388774158910010287610517323969658430319210348937837339320493516708663871843069149120152226290572558388418154182348628498134910499525339059104615099524682932692248783806910508243708686779324747023007942551428095561875748010195078217629933625058064331934150562481824542059699835710110842374247092066725536539287742231167208515251743987929585855891500076424796370111232929084806189627522587592028727246448001993559329920465068030896681768213681463238303623911273772070803114733933248447476518218039367192655490493674291613321321182513536751281647236840699475330901039096332509101892974572837024446376332855035721934815097163870913409616272505307444127966498317990780370384061992755149322409569722537958847770027004123563232206798623775643497959906784962014271607117025520933254858529659542962291506624367695199192908332685181394958865670949590579812729694043610009077294205261136886942023196775885002106348548563139602099178227619182910814930936019297344528152645231938519617227715681232467198983232709319570884599965571956724357449802645034858905953543618406799636154576123183885641624466824617294643367354196183644890843627745230206258162744882329176112228607515653347281639956315870602999475304572723597638365453568621572472226724986606487593891910990239311147665057499575422076752053655244128236922487474490797343077077084082372522104225264912964820194767716210966950459321173360158187600760428835986444691060375258507387916916045637790118799909552817373586978170321744994924763630419925788261993806634957784721420488670908949568114856001062708607643403541383149128817192297656219031574418566943986974562171502892597887940312732796047366941120645562132329504432087409810880795521810905592167361241540596282554969629914003953064176415238906374515061543078462029134216118539176830217964683108112755296972732768970223594507175948416958539681672035291792066298027170171353787907822734457087591702652507645413157139758980632097741929921075684167574421684899995282380431803323191931909995543353186345372637397644001190066513764032257287192003871360206320016900223329213254202354320127753614049656780035161969612870491122299052473653629640946449559956135633501168637589892163707061048337880621008165114268968680303483560210359290132685456169626577148392457529228407477188257177848538683407788009663355989279619557161564870281344618096929496733585710550284571968711168124884195528549158932434838819869811609295911048525035906438440863029249)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1037271408925625826363678512908114807640301378848195927406072240354442981214506408848428491183710780205962279104659,1037271408925625826764220900913654329005200740953743103538633890947146087997244925769657135055784208345502354354549,4671475623505014475985356932224621711869503600188234806958816556830823145622966650646123903095373975171552296493829101035693650295,69610105912678613430478203828047444455520017437739774818548040587482783392246072826472139986396731613237311668623784391103,69610105912678613430486953198101943365089969948881937514428301455856463580816764420430869284207387334817570068551572763128,172365918879967126574855679542003614081990576246636373548971897381806465078467831025005941876655364447462766462336836407965374977321265041407167541759]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 23463302330383134929421535677673296507441191911652951451270369686963735451754772159306738842310273245633000671687498769695678535925101075680192453003951340055820431266489151876379228636281291990749017048549985492907257319032708627886524201708798628502384112514005401503555237284095948949019818066871552001656475929180277407875481555590907119150575713576604867105817691168969023509038054418396074781976524085908078757293168202231297935060126534289256941648376839156948203188175086571272116902293418918993064076429481531684659654876847496791543099364586025485020655720682230932381677506855947176461911770471521682632345590300914916911300450902829849567777205759509889986327575778610347544957757799945229013952871716571671714772460166704126185884823237719365847932584450846799429464243002449697552918325461115047078487591088517433900496448097984240118582862551848902829569346457382472665376483759526536432694101248704705033776485438580007138690040258650497794397560594892300229740465217381308144884260940721777471914993083023628625195511999050515855131807909801226544383954447224417292945799105260010329515016657136183412705455676735958702249635915217962866700725409747740894741081577741273152760324952495632624804602045988409514001294341833106662909396961129279812210833251251467505127294805139779289722188720724910652758306083667100530640197006065293675649473714596210588276003345807086509603958898808825909150617245523849602363580769542528835416104374204318836898002660619806490455268619437042420742563668517074629644583357431254020552854329420544197395642432006079843295592769976396470220009665914715352570495707862915364975563177916101045474142821971687898387959652833334511207607286892833696689385636683281227955725386911763573476045607280239523096802870896049736113224084841230067575174882891210046911909511840793784738366490502059413647442646173448648841589317002786653216980214465033212288371513099767118809110062462978924367611270047857791013388177872364374408127596743089944059659946517969441869618847243005327685165016378416226044013643121167985581418916664701185602586683358791028306934021163338514714911449610161374078209169319555930071784180107810133196968558355924241224912201270462544696975004181003397920769522036704549779612200627633424730344252206843372738593579959426876326189378468189229735038899212247654851198912173380965676739049035638960040867458072664661257687285245491633369963377150452876906054944185150011253722326588626152192306810658140893232486410964701880176395317554320194942965380437665763018615623787838956054662899832786686799508540956390422581295728839374476485467357910015170980246347679626764014674170792951702127594432987916386300705601557235573640370251027626634300779706888508867137743393297178589509309438913067021659000172955889444604760667530971652525768806178371468478436917457893084)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [573443286565869274774732391242527032216988177702640381748132768727332540004827670042268710022590865977930]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 75 s17 12800 (Replay.Compact.unpack 75 12800 9649188858426746387231568847508468850388827040550498249342772530279323355161116031341605973661139776545778723701244725572280467509274248659154313033790707406444872637806916594185910579383783060540026310250900269558534706417684134308976693512205288183511562867013540398055282179810837587157308214317833772690757276207109192784273947650382396942028261762195291398994113864021574374808182488118810480723119889)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119410592241661899874042875720916786186214424175345269098635363806166992814728 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 12874
  rw [show get s18 12874 = 119410592241661899874042875720916786186214424175345269098635363806166992814728 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119410592241661899874042875720916786186214424175345269098635363806166992814728)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119410592241661899874042875720916786186214424175345269098635363806166992814728 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (119410592241661899874042875720916786186214424175345269098635363806166992814728 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=66 ∨ z.val=99 ∨ z.val=100 ∨ z.val=103 ∨ z.val=120 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=134 ∨ z.val=155 ∨ z.val=156 ∨ z.val=168 ∨ z.val=173 ∨ z.val=181 ∨ z.val=192 ∨ z.val=227 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b26,b33,b49,b50,b51,b60,b61,b64,b65,b67,b77,b78,b84,b86,b90,b96,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b3 : plus l z d 3 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j2.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j4.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b26 b33 b49 b50 b51 b60 b61 b64 b65 b67 b77 b78 b84 b86 b90 b96 b113 b125 b128
