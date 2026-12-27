import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 39729766433) (leaf 466329117457)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 70926889590849) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 52615184480)))) (.fork (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 68727329300533) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 97318524526761) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 434381398715) (.fork (leaf 112706183602189) (leaf 66526963769369))) (.fork (.fork (leaf 141304358904001) (leaf 4522455)) (.fork (leaf 59930162339885) (leaf 56318661)))) (.fork (.fork (.fork (leaf 4391265) (leaf 689)) (.fork (leaf 787387293610796814962434359326) (leaf 62127843434513))) (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 4588029) (leaf 54225993848))))) :=
  ⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 135804115935383) (.fork (leaf 55794309) (leaf 43433863667727))) (.fork (.fork (leaf 4407735) (leaf 53332555800657)) (.fork (leaf 43219853397) (leaf 4489677)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 138005018599635) (leaf 40133852209157))) (.fork (.fork (leaf 38118957065) (leaf 99509627953189)) (.fork (leaf 34636831121435) (leaf 4538825))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 137997098901563)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)) (.fork (leaf 4391291) (leaf 124807926014083))) (.fork (.fork (leaf 57731273482311) (leaf 452503003883)) (.fork (leaf 123709890928797) (leaf 109412615250051))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53328528793625) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))) (.fork (.fork (leaf 53332287332377) (leaf 1163737994057491022557568614486)) (.fork (leaf 70926621089857) (leaf 85218258280467)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 460020114175) (leaf 4227425))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 44535523155985))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 4522401) (leaf 4506029))) (.fork (.fork (leaf 96211495673899) (leaf 69827243663423)) (.fork (leaf 113812943986823) (leaf 455724622579)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 28039358603267) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (leaf 97318390046765)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4374829) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 51809779796) (leaf 4588005)) (.fork (leaf 55450203) (leaf 42145980485))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 435992208065) (.fork (leaf 53330676293657) (leaf 114912723574861))) (.fork (.fork (leaf 57285435) (leaf 4407727)) (.fork (leaf 141304224686273) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 4325659) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942)) (.fork (leaf 100616656707719) (leaf 476933612333))))) :=
  ⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96214717030447) (.fork (leaf 70927023808577) (leaf 15976165094388424707))) (.fork (.fork (leaf 128108608430249) (leaf 70925010280529)) (.fork (leaf 43756789853) (leaf 53926305)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 4571523) (leaf 4440523))) (.fork (.fork (leaf 48453926946) (leaf 129207851573347)) (.fork (leaf 450892194535) (leaf 4374827))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137996964618299) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 841863304062557166928214507540)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (.fork (leaf 49796268086) (leaf 55531042021381)) (.fork (leaf 4506083) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 138003407790235)) (.fork (leaf 112706183635021) (leaf 1020129090227928585098253926428))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 85216110829595) (leaf 15940131898786537499))) (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 44535523156041) (leaf 4424109))) (.fork (.fork (leaf 4440533) (leaf 69827243728991)) (.fork (leaf 48930482233353) (leaf 55614063))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 140202833862871) (leaf 53565813))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)) (.fork (leaf 123709622493337) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930)) (.fork (leaf 130307497500845) (leaf 120407060602907))))) :=
  ⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 4538767))) (.fork (.fork (leaf 54663675) (leaf 4276601)) (.fork (leaf 58384665) (leaf 72022507954179)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)) (.fork (leaf 4292909) (leaf 51407077454))) (.fork (.fork (leaf 4473317) (leaf 42334217707533)) (.fork (leaf 623) (leaf 53205321))))) :=
  ⟨⟨⟨(monoC true 21 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 1064685864255900868649226977326) (leaf 141304224751841))) (.fork (.fork (leaf 4210971) (leaf 461496689413)) (.fork (leaf 42686259806) (leaf 70927023349823)))) (.fork (.fork (.fork (leaf 444985893593) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 55528894341157) (leaf 4587981))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 575))) (.fork (.fork (leaf 4530727) (leaf 34636696870935)) (.fork (leaf 140203907735727) (leaf 464852542219)))) (.fork (.fork (leaf 99515801968661) (.fork (leaf 54430859288579) (leaf 4292907))) (.fork (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 140204578660475))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 14844279480323) (leaf 1079557465668652625655670014100)) (.fork (leaf 53332689936415) (leaf 139103322218653)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 911196409186092210184164016208)) (.fork (leaf 4571549) (leaf 57105189))) (.fork (.fork (leaf 66526426865689) (leaf 141304358969569)) (.fork (leaf 35737416622125) (leaf 85218258542619))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775308983)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 4235779))) (.fork (.fork (leaf 53332690018391) (leaf 4489725)) (.fork (leaf 96214716899371) (leaf 693292364427837485998026178580))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 53823291506) (leaf 1005271995260933923337441165334))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017)))) (.fork (.fork (.fork (leaf 57613155) (leaf 4522497)) (.fork (leaf 136904298930329) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 464449839883) (leaf 4325697))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207986053219) (.fork (leaf 137997098901619) (leaf 58384693))) (.fork (.fork (leaf 130303739076653) (leaf 4588027)) (.fork (leaf 52212482138) (leaf 631)))) (.fork (.fork (leaf 437334549187) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4506031) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(endC h 25 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))) (.fork (.fork (leaf 58399683) (leaf 11545476112387)) (.fork (leaf 70927023611969) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 655)) (.fork (leaf 67623924883483) (leaf 53959077))) (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 583) (leaf 101716972740661))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538827) (.fork (leaf 88521223397517) (leaf 56908557))) (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))) (.fork (.fork (leaf 140204713140347) (leaf 4243835)) (.fork (leaf 101716973494325) (leaf 593))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 138003407855771) (leaf 48934106505241))) (.fork (.fork (leaf 4432411) (leaf 70926889525345)) (.fork (leaf 85214231748619) (leaf 16079778123998781467)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 437603017411) (leaf 68727329169461)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (.fork (leaf 123709622493385) (leaf 1129071441495703231432567619656)) (.fork (leaf 69826572574767) (leaf 132507057627309))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56531679) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 4227373)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4424165)) (.fork (leaf 55401045) (leaf 24740152582149))) (.fork (.fork (leaf 4522421) (leaf 615)) (.fork (leaf 139103053652125) (leaf 114912724033613))))) :=
  ⟨⟨⟨(monoC true 21 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309361) (.fork (leaf 1064700371365736244199323451438) (leaf 66526426767385))) (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 124801482793059) (leaf 5014110)))) (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 53331750395977))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 141304358985975) (leaf 54494462076))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 53778831) (leaf 4506061)) (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590)))) (.fork (.fork (.fork (leaf 57645927) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173))) (.fork (.fork (leaf 4587977) (leaf 132507192058031)) (.fork (leaf 464718308107) (leaf 46732801122309))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 4210987))) (.fork (.fork (leaf 137997233119347) (leaf 48934106603603)) (.fork (leaf 58384717) (leaf 140204578857083)))) (.fork (.fork (leaf 4440531) (.fork (leaf 124808194449539) (leaf 55253571))) (.fork (.fork (leaf 53332690001951) (leaf 40669405231)) (.fork (leaf 139103322218701) (leaf 52822711))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35736342749201) (.fork (leaf 4522397) (leaf 57088803))) (.fork (.fork (leaf 70926620958785) (leaf 67627146567723)) (.fork (leaf 16408510665058967587) (leaf 56171187)))) (.fork (.fork (.fork (leaf 45501833335) (leaf 69823350956063)) (.fork (leaf 443509318355) (leaf 58006419))) (.fork (.fork (leaf 107211175518211) (leaf 4555181)) (.fork (leaf 4440573) (leaf 4587989))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827243532351) (.fork (leaf 43432789811215) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948)))) (.fork (.fork (.fork (leaf 4530727) (leaf 53332555767885)) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 16480616639220310139) (leaf 45631544647683)) (.fork (leaf 46843117578) (leaf 4260161))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588001) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)) (.fork (leaf 51944013910) (leaf 629)))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 53330676293649)) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892))) (.fork (.fork (leaf 4456879) (leaf 123709622509769)) (.fork (leaf 4342043) (leaf 16228362279233740827))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461765157637) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 70927023743073))) (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313))))) :=
  ⟨⟨⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 653) (.fork (leaf 67624193450011) (leaf 53942691))) (.fork (.fork (leaf 134705544077493) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 52231030431771)))) (.fork (.fork (.fork (leaf 56892171) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 4325755) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 452368769771)) (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 112707257376845) (.fork (leaf 53332287332425) (leaf 70926889394241))) (.fork (.fork (leaf 85218258313243) (leaf 67627280851043)) (.fork (leaf 15935627749403353115) (leaf 132506789159081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (.fork (leaf 69823350956087) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 4456865)))) (.fork (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 4473301) (leaf 69827243728959))) (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 5218380) (leaf 53582199))))) :=
  ⟨⟨⟨(monoC true 19 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 67626341195803) (leaf 136903762026697)) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4522465)) (.fork (leaf 54680061) (leaf 4301323))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 4309293) (leaf 4268551))) (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 55433817) (leaf 41877512257)))) (.fork (.fork (.fork (leaf 435857973953) (leaf 35736342700049)) (.fork (leaf 121510062301261) (leaf 4391281))) (.fork (.fork (leaf 57269049) (leaf 35737416605713)) (.fork (leaf 119311441764553) (leaf 4243739))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56351433) (.fork (leaf 5218911) (leaf 54335955))) (.fork (.fork (leaf 4506063) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 70927023808625) (.fork (leaf 4522391) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 4538755))))) :=
  ⟨⟨⟨(monoC true 20 7 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912858317003) (.fork (leaf 132507191861423) (leaf 48185458718))) (.fork (.fork (leaf 54431396159491) (leaf 127008828055651)) (.fork (leaf 55024167) (leaf 4309291)))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 69825498701855))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 53002939) (leaf 121510062301381))) (.fork (.fork (leaf 4227441) (leaf 467805692693)) (.fork (leaf 66526963769417) (leaf 26941189365777)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (.fork (leaf 460288582399) (leaf 681)) (.fork (leaf 62128917192783) (leaf 124805778268291))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475322802985) (.fork (leaf 4522493) (leaf 4235779))) (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 53746059) (leaf 54428711542787)))) (.fork (.fork (.fork (leaf 4424141) (leaf 138005152948451)) (.fork (leaf 40133315338245) (leaf 68725987057741))) (.fork (.fork (leaf 4440451) (leaf 4473289)) (.fork (leaf 16223910910703919227) (leaf 56711925))))) :=
  ⟨⟨⟨(incC true 29 59 10 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 47245819920) (leaf 133606032564323))) (.fork (.fork (leaf 137997098901611) (leaf 141304224768245)) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)))) (.fork (.fork (leaf 42414448713) (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 136903762043081)) (.fork (leaf 16512158879041675419) (leaf 138004481728683))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel)),⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56498907) (.fork (leaf 140200551833775) (leaf 124802288148579))) (.fork (.fork (leaf 133) (leaf 1188499817268455153417690808416)) (.fork (leaf 54483429) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 4522487)) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 70926889590897) (leaf 136904835899593)) (.fork (leaf 55990941) (leaf 871577492225609515379708264480))))) :=
  ⟨⟨⟨(monoC true 21 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44025258081) (.fork (leaf 35738221977645) (leaf 112711552966797))) (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 39192829977) (leaf 134702322065461)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 121506840682651) (leaf 466194883345))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489))))) :=
  ⟨⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 70925010083873))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 470624609051)) (.fork (leaf 4276531) (leaf 136904298930389)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 102814874558491) (leaf 463107498759))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 4456929)) (.fork (leaf 58384657) (leaf 72020360470531))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 4243757) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 41743278143)) (.fork (leaf 53188935) (leaf 4334095)))) (.fork (.fork (.fork (leaf 57252663) (leaf 1064700371882249584611865968686)) (.fork (leaf 141304224751857) (leaf 16512123694669062235))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 132506789404873)))) (.fork (.fork (.fork (leaf 55810695) (leaf 43354087511)) (.fork (leaf 29140078338053) (leaf 4538829))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 38521659407))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99513654517813) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759))) (.fork (.fork (leaf 133606166782051) (leaf 54893079)) (.fork (leaf 4243755) (leaf 137997233119339)))) (.fork (.fork (leaf 4211027) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))) (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 65428391780451))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (.fork (leaf 4972590) (leaf 123709890863261)) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (leaf 4538781) (leaf 467671458581)) (.fork (leaf 48933972287513) (leaf 141304358969585))) (.fork (.fork (leaf 136905775325399) (leaf 70926084087873)) (.fork (leaf 62129722662957) (leaf 16404006515675783203))))) :=
  ⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 460154348287) (.fork (leaf 679) (leaf 54155709))) (.fork (.fork (leaf 4571553) (leaf 4571565)) (.fork (leaf 4465183) (leaf 118210990497927)))) (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012))))) :=
  ⟨⟨⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 13745036271621) (leaf 68725987057749))) (.fork (.fork (leaf 4407683) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 4292929)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)) (.fork (leaf 42280214599) (leaf 53332555735117))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 16223858129850556443) (leaf 138004750229731))) (.fork (.fork (leaf 124801482776643) (leaf 123709085573325)) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 7147429601283))) (.fork (.fork (leaf 48934106603545) (leaf 140204578824415)) (.fork (leaf 70927023743041) (leaf 132506789388489))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 43891023967) (leaf 67623924949019))) (.fork (.fork (leaf 441898509007) (leaf 1030033819615609698665949691936)) (.fork (leaf 57809787) (leaf 39058595863)))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4506059)) (.fork (leaf 88521223397525) (leaf 466060649233))) (.fork (.fork (leaf 47830836387863) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 451026428647))))) :=
  ⟨⟨⟨(monoC true 18 6 (by decide)),⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137996964552763) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 50064736314) (leaf 4588003)) (.fork (leaf 55237185) (leaf 35736342749209))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821)) (.fork (leaf 4440477) (leaf 57072417))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 85216110796819) (leaf 136904835670185))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 35738356146207) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 57990033)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (.fork (leaf 66528037642341) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 67626072694811) (leaf 119311307448473))) (.fork (.fork (leaf 4211019) (leaf 46574649350)) (.fork (leaf 123709085556937) (leaf 4358445)))) (.fork (.fork (leaf 114912724066501) (.fork (leaf 4555237) (leaf 42334217674757))) (.fork (.fork (leaf 625) (leaf 92919001325703)) (.fork (leaf 67627817787491) (leaf 141304224686305))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 53332287299657) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 4260159)) (.fork (leaf 445120127705) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 70927023808609))) (.fork (.fork (leaf 457335431929) (leaf 4571575)) (.fork (leaf 649) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 141303956119769) (leaf 4563499))) (.fork (.fork (leaf 34636696870927) (leaf 4407755)) (.fork (leaf 112706183602251) (leaf 56875785)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (.fork (leaf 55040553) (leaf 4358443)) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384737) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (.fork (leaf 68727732084829) (leaf 125908377215173)) (.fork (leaf 117110136348821) (leaf 23641312026627)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 35736342732825)) (.fork (leaf 4260209) (leaf 112707257475149))) (.fork (.fork (leaf 53332287234073) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 86322064891931))))) :=
  ⟨⟨⟨(endC h 47 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 123710025113807) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551)))) (.fork (.fork (leaf 4555261) (.fork (leaf 66528037642313) (leaf 643))) (.fork (.fork (leaf 66524279119897) (leaf 53762445)) (.fork (leaf 54429248413699) (leaf 4440525))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 99509896421429))) (.fork (.fork (leaf 4506057) (leaf 464584073995)) (.fork (leaf 47380054034) (leaf 4374849)))) (.fork (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 58384705)) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)))) (.fork (.fork (.fork (leaf 99517815234611) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54499815) (.fork (leaf 931005867666333557036501762104) (leaf 7129))) (.fork (.fork (leaf 70926889590881) (leaf 136904835899561)) (.fork (leaf 871577492225609516479219892256) (leaf 657)))) (.fork (.fork (.fork (leaf 473711993635) (leaf 585)) (.fork (leaf 109410601984131) (leaf 112705378295877))) (.fork (.fork (leaf 56924943) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨(monoC true 10 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 39729766433) (leaf 466329117457)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 70926889590849) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 52615184480)))) (.fork (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 68727329300533) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 97318524526761) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))))) (.fork (.fork (.fork (leaf 434381398715) (.fork (leaf 112706183602189) (leaf 66526963769369))) (.fork (.fork (leaf 141304358904001) (leaf 4522455)) (.fork (leaf 59930162339885) (leaf 56318661)))) (.fork (.fork (.fork (leaf 4391265) (leaf 689)) (.fork (leaf 787387293610796814962434359326) (leaf 62127843434513))) (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 4588029) (leaf 54225993848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804115935383) (.fork (leaf 55794309) (leaf 43433863667727))) (.fork (.fork (leaf 4407735) (leaf 53332555800657)) (.fork (leaf 43219853397) (leaf 4489677)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 138005018599635) (leaf 40133852209157))) (.fork (.fork (leaf 38118957065) (leaf 99509627953189)) (.fork (leaf 34636831121435) (leaf 4538825))))) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 137997098901563)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)) (.fork (leaf 4391291) (leaf 124807926014083))) (.fork (.fork (leaf 57731273482311) (leaf 452503003883)) (.fork (leaf 123709890928797) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))) (.fork (.fork (leaf 53332287332377) (leaf 1163737994057491022557568614486)) (.fork (leaf 70926621089857) (leaf 85218258280467)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 460020114175) (leaf 4227425))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 4522401) (leaf 4506029))) (.fork (.fork (leaf 96211495673899) (leaf 69827243663423)) (.fork (leaf 113812943986823) (leaf 455724622579)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 28039358603267) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (leaf 97318390046765)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4374829) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 51809779796) (leaf 4588005)) (.fork (leaf 55450203) (leaf 42145980485))))) (.fork (.fork (.fork (leaf 435992208065) (.fork (leaf 53330676293657) (leaf 114912723574861))) (.fork (.fork (leaf 57285435) (leaf 4407727)) (.fork (leaf 141304224686273) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 4325659) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942)) (.fork (leaf 100616656707719) (leaf 476933612333)))))) (.fork (.fork (.fork (.fork (leaf 96214717030447) (.fork (leaf 70927023808577) (leaf 15976165094388424707))) (.fork (.fork (leaf 128108608430249) (leaf 70925010280529)) (.fork (leaf 43756789853) (leaf 53926305)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 4571523) (leaf 4440523))) (.fork (.fork (leaf 48453926946) (leaf 129207851573347)) (.fork (leaf 450892194535) (leaf 4374827))))) (.fork (.fork (.fork (leaf 137996964618299) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 841863304062557166928214507540)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (.fork (leaf 49796268086) (leaf 55531042021381)) (.fork (leaf 4506083) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 138003407790235)) (.fork (leaf 112706183635021) (leaf 1020129090227928585098253926428))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 85216110829595) (leaf 15940131898786537499))) (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 44535523156041) (leaf 4424109))) (.fork (.fork (leaf 4440533) (leaf 69827243728991)) (.fork (leaf 48930482233353) (leaf 55614063))))) (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 140202833862871) (leaf 53565813))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)) (.fork (leaf 123709622493337) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930)) (.fork (leaf 130307497500845) (leaf 120407060602907)))))) (.fork (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 4538767))) (.fork (.fork (leaf 54663675) (leaf 4276601)) (.fork (leaf 58384665) (leaf 72022507954179)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)) (.fork (leaf 4292909) (leaf 51407077454))) (.fork (.fork (leaf 4473317) (leaf 42334217707533)) (.fork (leaf 623) (leaf 53205321))))) (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 1064685864255900868649226977326) (leaf 141304224751841))) (.fork (.fork (leaf 4210971) (leaf 461496689413)) (.fork (leaf 42686259806) (leaf 70927023349823)))) (.fork (.fork (.fork (leaf 444985893593) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 55528894341157) (leaf 4587981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 575))) (.fork (.fork (leaf 4530727) (leaf 34636696870935)) (.fork (leaf 140203907735727) (leaf 464852542219)))) (.fork (.fork (leaf 99515801968661) (.fork (leaf 54430859288579) (leaf 4292907))) (.fork (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 140204578660475))))) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 14844279480323) (leaf 1079557465668652625655670014100)) (.fork (leaf 53332689936415) (leaf 139103322218653)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 911196409186092210184164016208)) (.fork (leaf 4571549) (leaf 57105189))) (.fork (.fork (leaf 66526426865689) (leaf 141304358969569)) (.fork (leaf 35737416622125) (leaf 85218258542619)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775308983)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 4235779))) (.fork (.fork (leaf 53332690018391) (leaf 4489725)) (.fork (leaf 96214716899371) (leaf 693292364427837485998026178580))))) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 53823291506) (leaf 1005271995260933923337441165334))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017)))) (.fork (.fork (.fork (leaf 57613155) (leaf 4522497)) (.fork (leaf 136904298930329) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 464449839883) (leaf 4325697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129207986053219) (.fork (leaf 137997098901619) (leaf 58384693))) (.fork (.fork (leaf 130303739076653) (leaf 4588027)) (.fork (leaf 52212482138) (leaf 631)))) (.fork (.fork (leaf 437334549187) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4506031) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))) (.fork (.fork (leaf 58399683) (leaf 11545476112387)) (.fork (leaf 70927023611969) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 655)) (.fork (leaf 67623924883483) (leaf 53959077))) (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 583) (leaf 101716972740661)))))) (.fork (.fork (.fork (.fork (leaf 4538827) (.fork (leaf 88521223397517) (leaf 56908557))) (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))) (.fork (.fork (leaf 140204713140347) (leaf 4243835)) (.fork (leaf 101716973494325) (leaf 593))))) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 138003407855771) (leaf 48934106505241))) (.fork (.fork (leaf 4432411) (leaf 70926889525345)) (.fork (leaf 85214231748619) (leaf 16079778123998781467)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 437603017411) (leaf 68727329169461)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (.fork (leaf 123709622493385) (leaf 1129071441495703231432567619656)) (.fork (leaf 69826572574767) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 56531679) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 4227373)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4424165)) (.fork (leaf 55401045) (leaf 24740152582149))) (.fork (.fork (leaf 4522421) (leaf 615)) (.fork (leaf 139103053652125) (leaf 114912724033613)))))) (.fork (.fork (.fork (.fork (leaf 4309361) (.fork (leaf 1064700371365736244199323451438) (leaf 66526426767385))) (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 124801482793059) (leaf 5014110)))) (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 53331750395977))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 141304358985975) (leaf 54494462076))))) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 53778831) (leaf 4506061)) (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590)))) (.fork (.fork (.fork (leaf 57645927) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173))) (.fork (.fork (leaf 4587977) (leaf 132507192058031)) (.fork (leaf 464718308107) (leaf 46732801122309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 4210987))) (.fork (.fork (leaf 137997233119347) (leaf 48934106603603)) (.fork (leaf 58384717) (leaf 140204578857083)))) (.fork (.fork (leaf 4440531) (.fork (leaf 124808194449539) (leaf 55253571))) (.fork (.fork (leaf 53332690001951) (leaf 40669405231)) (.fork (leaf 139103322218701) (leaf 52822711))))) (.fork (.fork (.fork (leaf 35736342749201) (.fork (leaf 4522397) (leaf 57088803))) (.fork (.fork (leaf 70926620958785) (leaf 67627146567723)) (.fork (leaf 16408510665058967587) (leaf 56171187)))) (.fork (.fork (.fork (leaf 45501833335) (leaf 69823350956063)) (.fork (leaf 443509318355) (leaf 58006419))) (.fork (.fork (leaf 107211175518211) (leaf 4555181)) (.fork (leaf 4440573) (leaf 4587989)))))) (.fork (.fork (.fork (.fork (leaf 69827243532351) (.fork (leaf 43432789811215) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948)))) (.fork (.fork (.fork (leaf 4530727) (leaf 53332555767885)) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 16480616639220310139) (leaf 45631544647683)) (.fork (leaf 46843117578) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4588001) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)) (.fork (leaf 51944013910) (leaf 629)))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 53330676293649)) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892))) (.fork (.fork (leaf 4456879) (leaf 123709622509769)) (.fork (leaf 4342043) (leaf 16228362279233740827)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 461765157637) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 70927023743073))) (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 653) (.fork (leaf 67624193450011) (leaf 53942691))) (.fork (.fork (leaf 134705544077493) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 52231030431771)))) (.fork (.fork (.fork (leaf 56892171) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)))))) (.fork (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 4325755) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 452368769771)) (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 112707257376845) (.fork (leaf 53332287332425) (leaf 70926889394241))) (.fork (.fork (leaf 85218258313243) (leaf 67627280851043)) (.fork (leaf 15935627749403353115) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (.fork (leaf 69823350956087) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 4456865)))) (.fork (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 4473301) (leaf 69827243728959))) (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 5218380) (leaf 53582199))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 67626341195803) (leaf 136903762026697)) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4522465)) (.fork (leaf 54680061) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 4309293) (leaf 4268551))) (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 55433817) (leaf 41877512257)))) (.fork (.fork (.fork (leaf 435857973953) (leaf 35736342700049)) (.fork (leaf 121510062301261) (leaf 4391281))) (.fork (.fork (leaf 57269049) (leaf 35737416605713)) (.fork (leaf 119311441764553) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 56351433) (.fork (leaf 5218911) (leaf 54335955))) (.fork (.fork (leaf 4506063) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 70927023808625) (.fork (leaf 4522391) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 4538755))))) (.fork (.fork (.fork (leaf 114912858317003) (.fork (leaf 132507191861423) (leaf 48185458718))) (.fork (.fork (leaf 54431396159491) (leaf 127008828055651)) (.fork (leaf 55024167) (leaf 4309291)))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 69825498701855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 53002939) (leaf 121510062301381))) (.fork (.fork (leaf 4227441) (leaf 467805692693)) (.fork (leaf 66526963769417) (leaf 26941189365777)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (.fork (leaf 460288582399) (leaf 681)) (.fork (leaf 62128917192783) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 475322802985) (.fork (leaf 4522493) (leaf 4235779))) (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 53746059) (leaf 54428711542787)))) (.fork (.fork (.fork (leaf 4424141) (leaf 138005152948451)) (.fork (leaf 40133315338245) (leaf 68725987057741))) (.fork (.fork (leaf 4440451) (leaf 4473289)) (.fork (leaf 16223910910703919227) (leaf 56711925)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 47245819920) (leaf 133606032564323))) (.fork (.fork (leaf 137997098901611) (leaf 141304224768245)) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)))) (.fork (.fork (leaf 42414448713) (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 136903762043081)) (.fork (leaf 16512158879041675419) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 56498907) (.fork (leaf 140200551833775) (leaf 124802288148579))) (.fork (.fork (leaf 133) (leaf 1188499817268455153417690808416)) (.fork (leaf 54483429) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 4522487)) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 70926889590897) (leaf 136904835899593)) (.fork (leaf 55990941) (leaf 871577492225609515379708264480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44025258081) (.fork (leaf 35738221977645) (leaf 112711552966797))) (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 39192829977) (leaf 134702322065461)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 121506840682651) (leaf 466194883345))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 70925010083873))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 470624609051)) (.fork (leaf 4276531) (leaf 136904298930389)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 102814874558491) (leaf 463107498759))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 4456929)) (.fork (leaf 58384657) (leaf 72020360470531)))))) (.fork (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 4243757) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 41743278143)) (.fork (leaf 53188935) (leaf 4334095)))) (.fork (.fork (.fork (leaf 57252663) (leaf 1064700371882249584611865968686)) (.fork (leaf 141304224751857) (leaf 16512123694669062235))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))))) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 132506789404873)))) (.fork (.fork (.fork (leaf 55810695) (leaf 43354087511)) (.fork (leaf 29140078338053) (leaf 4538829))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 38521659407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99513654517813) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759))) (.fork (.fork (leaf 133606166782051) (leaf 54893079)) (.fork (leaf 4243755) (leaf 137997233119339)))) (.fork (.fork (leaf 4211027) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))) (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (.fork (leaf 4972590) (leaf 123709890863261)) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (leaf 4538781) (leaf 467671458581)) (.fork (leaf 48933972287513) (leaf 141304358969585))) (.fork (.fork (leaf 136905775325399) (leaf 70926084087873)) (.fork (leaf 62129722662957) (leaf 16404006515675783203)))))) (.fork (.fork (.fork (.fork (leaf 460154348287) (.fork (leaf 679) (leaf 54155709))) (.fork (.fork (leaf 4571553) (leaf 4571565)) (.fork (leaf 4465183) (leaf 118210990497927)))) (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 13745036271621) (leaf 68725987057749))) (.fork (.fork (leaf 4407683) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 4292929)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)) (.fork (leaf 42280214599) (leaf 53332555735117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 16223858129850556443) (leaf 138004750229731))) (.fork (.fork (leaf 124801482776643) (leaf 123709085573325)) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 7147429601283))) (.fork (.fork (leaf 48934106603545) (leaf 140204578824415)) (.fork (leaf 70927023743041) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 43891023967) (leaf 67623924949019))) (.fork (.fork (leaf 441898509007) (leaf 1030033819615609698665949691936)) (.fork (leaf 57809787) (leaf 39058595863)))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4506059)) (.fork (leaf 88521223397525) (leaf 466060649233))) (.fork (.fork (leaf 47830836387863) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 451026428647)))))) (.fork (.fork (.fork (.fork (leaf 137996964552763) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 50064736314) (leaf 4588003)) (.fork (leaf 55237185) (leaf 35736342749209))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821)) (.fork (leaf 4440477) (leaf 57072417))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 85216110796819) (leaf 136904835670185))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 35738356146207) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 57990033)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (.fork (leaf 66528037642341) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 67626072694811) (leaf 119311307448473))) (.fork (.fork (leaf 4211019) (leaf 46574649350)) (.fork (leaf 123709085556937) (leaf 4358445)))) (.fork (.fork (leaf 114912724066501) (.fork (leaf 4555237) (leaf 42334217674757))) (.fork (.fork (leaf 625) (leaf 92919001325703)) (.fork (leaf 67627817787491) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 53332287299657) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 4260159)) (.fork (leaf 445120127705) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 70927023808609))) (.fork (.fork (leaf 457335431929) (leaf 4571575)) (.fork (leaf 649) (leaf 827006209981051255601953849414)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 141303956119769) (leaf 4563499))) (.fork (.fork (leaf 34636696870927) (leaf 4407755)) (.fork (leaf 112706183602251) (leaf 56875785)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (.fork (leaf 55040553) (leaf 4358443)) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 58384737) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (.fork (leaf 68727732084829) (leaf 125908377215173)) (.fork (leaf 117110136348821) (leaf 23641312026627)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 35736342732825)) (.fork (leaf 4260209) (leaf 112707257475149))) (.fork (.fork (leaf 53332287234073) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 86322064891931))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 123710025113807) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551)))) (.fork (.fork (leaf 4555261) (.fork (leaf 66528037642313) (leaf 643))) (.fork (.fork (leaf 66524279119897) (leaf 53762445)) (.fork (leaf 54429248413699) (leaf 4440525))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 99509896421429))) (.fork (.fork (leaf 4506057) (leaf 464584073995)) (.fork (leaf 47380054034) (leaf 4374849)))) (.fork (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 58384705)) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)))) (.fork (.fork (.fork (leaf 99517815234611) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293))))) (.fork (.fork (.fork (leaf 54499815) (.fork (leaf 931005867666333557036501762104) (leaf 7129))) (.fork (.fork (leaf 70926889590881) (leaf 136904835899561)) (.fork (leaf 871577492225609516479219892256) (leaf 657)))) (.fork (.fork (.fork (leaf 473711993635) (leaf 585)) (.fork (leaf 109410601984131) (leaf 112705378295877))) (.fork (.fork (leaf 56924943) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,105960926560810311716915,127596536662731886648,64095750325580225478420028559420,2406369449143321308242870538851336695072803688386630,127596536630518583373,116292382422731106390094,8451416384296620163979120721,8448998237527640862274719827,8448998237509485726276882516,2520761214370643857659362973193361171407852240965737,8451416384296690532723298411,559878120757257931113495510918467723,35851022341574541462648489885639014172692625,126803903128046243995,127596536630519107746,8212023098997335974059544740,8151540208415268605921169573,3822993396831870252159535780006,36775956647,38386765992,40534511785,41071448234,43219194027,49125494956,51273240749,51810177198,52884050095,53420986544,53957922993,54494859442,55568732339,56105668788,56642605237,57179541686,57716478135,58253414584,59327287481,59864223930,60401160379,62548906172,64159715517,64696651966,66307461311,66844397760,68992143553,170744811714,65205646988452136111023738425539,1901354979525,1907260625094,8451390126077147916300030170,127989809984170758364,70363060031578063471875343061222,15624128417435894,15575371702440183,1038482444534174224814330,8451416384314775299976958240,303476245283290184458277191,64095780549316011654508101865800,1761687081299,146312696148,170726461781,162674381142,145238757719,146312434008,147384996185,34167442295173537261249508619067484918094795101,64095819234942239322641692463454,281811021314179117142555161706762604895,133426352480,37971087502987729356439623719227748,121467850038112489829,121467608145554379115,117432083801528930672,281815159004974887521045105129060307314,121503834853592469879,244597424051107799771622916636940865913,252573684006177816238196290913606439290,2406369449143321308242870538846614328589934043173244,2463393257453686276634738253743403428036781065474439,8153984033592630577723019658,567244319581955947308330195986780580,281815158975264327168581929053797487013,148461097382,146850484647,145775432104,150606221737,1840079802794,36957883831869559687298856538375802176246214,959924146214113622600290760,35966589411049720985201882223980811816899017,36445706983674402341758313671244741458629069,36565486376830572680897421533060723869061582,69471743202997441995268015886801,89162127092199144606650601701643293897115918668244,43812342201985809133755960339599829,8482855539588811134073934296,15324652449206745,1797660381660,1803565961693,133426549215,15320253865824736,309730488805485317272237347229064040931,1031704150026294503215590,69236481321630906087779769586153,1798198039019,121503689719131476464,1798735696369,311057201673539447808240220712296157683,2513357845570302304316199715619062660187603471077883,148997968380,126769088193474859518,122729011869162672639]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1768271077397986680804304535225873279947212636844151075482181327066095599567116098203389816659119880033761113958041464681313946169292158241939746433241211719791880755648995780077541926133748184556805484737962795792247662867059902127503586729204060778421577871519902314028145083657022550026886786338510806391054911431854495286952881552753603922620967817710481006695137651758999715206751991993029515949423217716558054990290495296629307260551080453850797776659321910401210808977979050299233582736534404782230074642349847183754081437046525591401069438778011985018403062846895110028513990695075546819662917612121075941752906506059481739716485425985720842124223956353567504362845745334396939693863496357012199951989847600180505025422431432064253243346311771057197295101767671038544708011042010742730880396485257400795624720758938087363274691855955513841853479461652692612278038988310493179375602227201928079764700050538251643191643629738924999623046657719155241623093682853264965882047860420616004365625865031747120508025778029090784486342475550523669041306451001525315191914790900920634840308029745352269585710937530545987305164853892491133080510853679490663032578690731694494378897327350177641013276369147655355574209235284297105251101750351946371148921649553100143420097164741577209829669054503117322963559778478726352646120529556954268624696622823713887399406780891005342829403905562942586065060603251879052515635661114548776242033422516790803480193467321840401473553818897078878330473061638763608734695114195012812983358757366981413462520846783775527029422840847856653864749069396261066110650251248042353784217260351073274671209513708522356136962301788941917529473991254041295397597827892712736469937796759044461782172023334135717187047829978885206871148526570204212178468567720257115439984589881038182633421706587564810298277662609622317161836261596144262017237403949650883861810641858548990140102865167811664334707894358715819514173365054814248937791143898634632873075697278753314405594535812677571913388446673809424142584988700475735929259327538452233363013136346225310765979271286567949079440070848472199285986871420386628334553285921830589753713039167236364882295000067442278999831023772045546751011299807707319629858297139242999249358968318530560744611651227925005186200248949605478099335378827070276747007150856075081949564003643594524510749631436547537319155403919945159545317727983835916578092498115976584895853584472897137740380672110143397354502569454897644513503908408883004654200249688089266327791763583471712088709967053810369055664031250280696880480590280300883831135907516180783234390406275093541862847819542914959714602935400476723766086714829442147701100636657611659730667039918707356903979322322688506732374071425032190346482196488947993155609175843248776713875065951054847144181581671917946364571140361046938428967265796323012825264423687555339206893493024991088693953540324721769501549530652903087771917245495694529277823975447551831418452889315683956376410356292887428476674052078400760530841830398863782540819948727561495352974694054894224311368828656684677092061728368580140558729836761751102175553040688451933162351830887180646694693913406966190472781783928634265148935083531729691997309538756537617047629101749674379707050)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [133427401216,1846523040257,121503641340619854340,66797251107861371433813862617608,1834710438409,306806014093868873628156406454549713856738529804,15223485031092757,8451718616184010128357429785,281811021314183953288591506789509632538,121467801659600867867,15421421283807773,148459786787,123125328636371276324,15131114779873829,119089606531404501544,64907355517322089671424339678335529,126764729727234609706,38682501290526603175637321275183071092642352,4721985020816235739213540194724495856180,730416145139295392617681729139864373028979547398476341,70581075010332554258768285504057,147386044998,3693336544184603208,37808897559263344393583660550427209,15025548778312270,244597423605448176703030321461914473049,28558890617733658046795812816556641,148458738274,147386438243,122296565148254540391,127161046494980149875,1051739115552189626389108,8536051226968805609590755961,8398524109233535368553403002,8345329897430965788102201979,295711850490400802892152438136455230352657584764,126372767029025149565,8371927150906203168004215422,299636857868592382855278540348353406693789504127,300618112435399213213567773608324810233218175616,27585295333006009325259093646643841,305740289611161949215212099532488086147,38682441475266792854423040603865357403099789,128386126751916298912,8451413137669663191098036899,1041729071504341245629097,121503834854666343083,126764681347112178348,123918058929422537390,4971874301383395579727426818735,8451413137669733559842214576,3367337155829698736964179202742,68800059097207241285037682954936,4736606528769869814110629977566932472512,88066000728069408861265608118170708138271052141249,69235813985132034476676201386692,20402606792,1870148244169,41945271053836209382297112546185931,69235813985132070505473220350669,69907439983678096490954147074767,3268289863133308068728265839312,70581075010332608579074835452628,123763725013,70581073804653415921418541830870,225985960004830868458990729612585734871,15623750214062810,145237971682,120674974606304744164,69235813991036703948119510979305,303082726124846467286565897874597745386,4736615763168766612058005986942802563820,4692738435204877347167925724912848835309,4391827956366868537898994395501104829167,141476008690,69235815202176403069772645077748,69235818830280045900932190638839,549169008486529847832570688017601282,14590089022247683,303082401606292808860307489078749958917,281815078043705989663732045959830704903,15623756119839496,4736713942984869075854294350433337348873,329669233399475295934678516137870136079,25962128096455789640779783696323345,285804709538530755002259443106014761746,300614900168525521312705396251091406135830352660,1045270882404120682926872,127596536656289436442,249914985150582943811691784691282252572,37561895626732384739211792467493757958066991,127596536630517535540,2463369707893980547608617632747528061826843776488247,1038482426519775446143802,2504646386298111504377845128535401736278846,244597423575720690355786573903255999296,69927249525980883532012458185538,2635308834400125780231226743732519950226244,35846810017893550646062774416254204423279429,7962950732034438240679072583,36997412994932236559293698757727063,1798197318488,314843287451682364179987028236702886542369756003,1791754802021,2463393525062628659002215948534472342434185234977644,1051739561584473791107949,301819652241779611036573086726936753138049323903,576495316749756603471949587488772992,4646336825053666954309271387596708221825,1864239780741,8451390411280832438460289940,64578777929998067599363836842903,94535470996944893688172662026522354586398214559959504111215709244625830,37484250259842012524943799266415531,1845984662448,1038482372476579113145269,534384577714799559840647967656154038,1845986104247,20179921358465786304475006929977178166593191986935731142,27720473559135136610661857343848516677261669170756918138361387202616857564,301819674035807022539834598100551240577257149416,51297526600425574773013932431859986595673687981437375440917354516350205855984096237,1857798706158,432614029955274399885360657861320267923326687364335306597011249710354473223072619009023]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2269785755056191089427359132364975058538597229502670909495970422562651757514968607722651709542871370598558325067557427130901753224883711100183853708098534144456692460814213964847730254574378191861673668966779450822040366469993002359180175343559199134233210850580274577433961002786840309431939199948909827153945568742253370817121101431507563058400101108936961352594461831719380333153516641461620996533886601993369111321578773179906364956406146841215181347520657334417537560112475802920106922819492593490629655086292939806742630765141384004988801160170355986424158876031373594390331905948175669104683999233784927819847172999962475149065696740214146699900492355185645783709884773634262212608712057242830068270304579550335428158693255494270489427142175437491259945914312376031241617212132079790643227817740627901392096551666720911805576286621827607121219955329760375380894319944245588517251290259005683403875816122720413684415013118813806038741964551738499741009089380047656485797848687707964721523451686649877264562272913487305399816706183655745284960753108237497757980738731535110644512021522914552224924354075718781374800144083931106247209196326641119721548312624850628970667596624605213115321209197494622670849007494167422003467916423790433642457491089725741630391209273374114671937248363928940634799850208070429535858094906424416662884398985229673794388915925329506896095238086173123971130641828330801707731726849238914390269355971951672267403355810912298422719006559104921175262099698182271064984343740863159720622033993196827886237728475163612859557429649374400560213893645230858241717451109803428022342154263178834593494919845636089340022571872440400470137975886458904399148907848524859320187993493994027542102950244766371268553209085483558554278278115438180295946310959999736710633722169036488943997047675361903754194478503567869538771546694340002727990861384566190723491163166257998425189295224528576937770883470666699200040352033467950637816947638919295252793395717464042368343642839041660025919159800982010431109593722313439392425439100587499126529569358699342519525801106510344723188777582835789444812535476849372987814813037764871998014462176882752391464129767489761117617277652336201569381337211448308404336559431392839607964988172287015293861812514101954790077501184409004899771153404693056772547814168416465485204563847410143696234427249962414377918426035762633669347065389886779250753807792416336717334162905828671084239934913792538067943385875991276606834440120702398305924694619949464375490783097753667182243901284423896784816181297702696650241811986981646329309603381418554374914934270890586877870957564633712578387210279993586452016129868178490115997033592377732087842975259566929188034275344809486310295845085327273749016531025720827722289376607791646473035707807774766114870332873897363006922519209021095551897773684386941863691479288485230996140428959779094730433208644840353751920094301862308717932538820369805336787116336954079773709758909953288807361460805613513614059787034434306832837949769377026315302270407342819073920130863541046479106947200406720632950834991552729710671854803548030875506703533741132671042656807555361156931433206902813637415153866569804849594957238086263198560172931748920322931875984519704501443492435184856720893471076578362964801193587379094)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [69726994851517377502556818709483246039268290134850870517324286655974162062751774637966747409947137156,42269611266746657269405941041075336,730416145139295398599856786899428540779917382645847182,117432079554097222799,1031663868564554741027984,1031694024579704590013588,2463394331079944608313609844536031416303663672562837,2308641085631612934034811810755975228691609,300614932836962703964565171835992967791050331296,36843219267795362675362925625846748806223024,99063207089,30506011840789485154589468643824820,212692057483966287548131021742082004151,8451637450077511537241461947,14836409692427452,69927251863552292394157164565694,28052094519704157749233610829895646788241204569810176900537170574895584481,2504638410930206115896554092266696118506725,233962301564917945434110957298710517035,781951241554674109054258028170903110978615626195900585779837311527905826130,4203478855761973901354729131604803010041177,429928526649655623332703438936867838508500679230434605841212714045076871398579187914088,38182532481022824322102870776916055474521315185916494729604580778554544917748159841729665499115177682045604304350,321710068807452748891869952414885832137600575418403660980857229926674329439900329803826258807472384497427441015163906694537269267157587455]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 324620474640143108436816828611480037548017035938177568116218030587507969168304572086645342723865059324550138090734134803493720583979718353643770842098000002095191506546135698954207368875300997473636280580830407591839559106935415266329183280934829503489172693342493597835426065875456261673683874099288140283985114544291306149515637760185437494229199805214853710638949322125572074833846227092487118046374037296247398993530581122274052352411403243723046591042927567219632202356867140586910202084003025320516351456093613867247884414527875962707505774206305411185248846540317804340805695507177461234801100534219717591790164443649464857258438027217917512623684639563701690610760960866977819470092657270650559625405025031991785313810536658018143130457668333113257863209622973695784157251589736833154077133918077378357994807158934516289974491315741798841636142692764544265159029030846398203301440114261272612042822140015709755416083968372389068692574140097526817814348690776529664015644054659450185322743422245809267143477223973727324244905934063063584336757598256680003411245788508103894344291806368383474627996051091604041308492540496713868377794149931678863341357611827196705254791978037085208113671505911963596402170072458212737392387721493591887384715561480061427029450659406813010271141467002070942549841939499807387298271644467294073590438069007056624902110492651102934274755730374637160116730529013111424649039505555861226090388853898330843612838604674628179736364793846330091880166200767707911943248023521113186131159466437116710010251232554219000920564317778503088799667510643853436544193840865919215312417216517207749360053177963541516777582497142867331633769392126893522298499614867217661999314529970856012964072568142925363910587765926353573998810760868440107372510939608562516593551876055036819605376837699911497209138443833015954114723518028005031098036870664756169250995560454836267839051185153780797448709386580510907020952362529528822069915656525267188198187095622570975879553247106242248207231919562308327092631941190427321075113813720123733935557134774137977788044428398707337555219743143747733258493065531612883905975453106437042309179529162591234718310735300771725932485423649361158103454872618955478934428624811636499404356332792843012923859645901836997659434219129514397274559742608840939105563362911250631541692030312714381747922671583308054840172484918334031729117453972230229697883821107442278527114504181696661122848172401709565268850641319169119286127010320671735843998201433230335151415793344901136301798694598917230672956686263726748826265933702760650306806464574879760655282371635120153529577161345094217355445549359218185157953914073574570242815077360310621193998362853960889455828788659902318782358500356374733682580226515130301282838668179621527329360952787376463564768945376880)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4660953671999422522621019382604735611855696068674566798107541588628558610045364060480909920414465297588787067,528804914549391173715474213238839167,8507248037779784481425692548,300704310042328689977624607956882566302398519173,128386078372599273356,8156659550091542019687159721,36946602627782023759976401093384304265893804,37305940807250534777393724678832251497191343,37545499593562875455671940402464216318056369,15276268031678388,37572784662473795348920734756678379382871992,36843219267795303283255259598344668337510330,8345251977951424170941323202,8318655609919902329097787331,8292059241888380487254251460,8238866505825336803567179718,14735224557115337,954805959530274088916939,5358039045545741793034449819597,124314375698778888144,3169205088571114717585278277586,559878120757249813249022404493907930,4338039321449963725856814864347,4337971620718603565688125331420,2415140153834836831995979188903587743662940134414305,274454940333379726998607848,3169280043743052467044669724651,148459984876,123918058931033348078,4912455596463784758257938601967,303467979844908465599125492,8451637449356935600889206773,38682441475266792854423040459743572257478646,29857420400348812579478538015905783,27585869709377320450984302746441722,30506536735829361033118351235913723,2069083619378608670623304015164262036445180,37970849813664483375029323816409085,36997363477330665144080504037939198,38433018487753313394195782588405443281426431]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 16139295723721130283211555997252728389367017343469265039712444734806196597459157325570200324199603466655429425154153798857150356137065437654026175340461387473995478529453973399839696301430416586550825678787211054838545602734797052964715648150300707521362575636781707073718180783074335597617239538701555265216997822389572196107036957957426717892279677139154301031781064517491760041059349784511313632037725556776369283234473412431438928581822318939135108934309850527088078548524772188052996759650035795959225844859566464173421269773217202174415609786988684412203042153996453482508454926121041272402842804933790877182559671158440152864829535088642214758980920867867098383371708739683275146411352275361880799489737748146208387795251644337567529346991902453814177258832135516753143821017815421749161132060344941734231856323202458494811310510051713734669837164730356904522652549897647088455677837965536722287611133719109702608252968997319806533531366614505889635637338797982189697470904206044755576748421005741539465083237715945737646294062996181012325165011790411810887875713722671026686474743060278433381952428187755019880961014612276838712659893716616181801249541596701246695198367521842429835170664023576120449268186233431693665620926004833900075308944707068433786729472704790343942057343052832312381999828552928946790329255178840887034469093287385055701168651668696186966472678446060186646934203725743149656971843073125000005038853641079597052321909546995212409793018943104648089750938883996822103282543897371875500870715047578137494634695069020856611372610864750108568060115848188069766845720159566918589092367116593811805002052071500147041970567586308080456951562174411030408723551764544236324217943794037892040106556385416674644618379737737588037198926802018211303729717198558537986601744377251348366731012084486885920643511857997053310565435056115240520712781417849603096282107897809356123571840366192031119591281195621760920487511854204803924108033283998579275856535584051669861644212297268473134601331174232034391693931522802577509563952867333281031560265131126304844021563440659207763842057955359495361513709185071376043504373239787639342510175915667415802244264105597583025131252918496297956284775585025706900838657267164681942806588393833397452634003539608153051089364378005193268425975627958533257905720678658762676537783402146443003699371393853071921518081837542780661762165759373421560716569573225543696810543310539817658836268701802919581054206481350302442886406055266726005602427688123973806252551945214573820373634254763349930718726812734674973916760787519884325001525647902303986122208085561861983356472442373010390732626838926170554440826746571509246290842330228452910042842604704771390684153311857092470820302423637356341267417924516884607551014930642735134162629823868693871689134419475935991083716673293439319105085122527317698312894103711757101047193542618018484073289593)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25962752096817538778953089885313024,25962742118342495460176383590799361,4912437462133768681051288770562,4516285764802221305012859181059,3307908780684086572792720857093,3307908780684086572792722692102,3644650234838908665829292251144,3486193907448908483640414967817,3486193907448872446047302981642,3644650234838872628229737814027,3644650234838908665822849800204,3307908780684086572791647115277,3723878398533908756916214700046,3367337155829698736967937300495,3486193907448908483642562451472,3486193907448908483642564024337,2773092081736095763897082583058,3486193907448908474844321945619,4120135278462438794663798773780,4991683760158784831759117457429,4991683760158820886948710455318,3723878398533908756920509667351,4516285765982939033117445462040,4516285765982939033117443495961,4516266421989107470946063882266,4516285765982939033116906625051,4516285765982812925730270484508,4753999269073784576075503769630,4635142517454610866992379992095,4635142516864261006841076127776,4991675297235325671585865275425,4635142517454556817199781779490,3723878398533872701730916669475,4338039321449963725853593114660,4753999269073820613668615755814,4753999269073820613670764812327,5070913132336882697304813869096,4912455596463820795857493039145,4912455596463820787054957565994,4912455596463820795851050588203,27585315112239720600590357585598510,29856945013239396743135804331038767,8451637450077511537240414259,1762224019509,1774036621366,1810011363383,1810548299832,1834173503545,1881960847418,1894310385723,5486784809631421341623958739004,44785977091124784314196519618746429,45434994447018386152554990564087870,44786076203709068153779755927017535,45435113311025921607346067968170048,44461557650050641426996599906441281,42999599746691952033254819246708802,42837340469862738669863241236420675,578212002633638396551788109022763076,41863963074673623860926996015355973,42513000181990477314493308056508486,578212081861802091551879200240179271,42837697076396882880950791602772040,43486734183713736334517103643924553,38803245693227757678421519636638503999543370,2918428407213271075427887035313955492239435,146312370252,146312632397,5397653126802873961831221794895,44217990394058842542234905365321809,44218049870799285927118155486926931,4331965884616523138721411773764789704790,7883151592712914041070688345,139866052698,42269433000960491897992718200412252,42269789607494636109080268566763614,138792245343,138791983200,138792114273,41944914447302065171209562179836003,145236924516,145238628453,43893650181148394655126076870432871,150606682216,150605961321,5556109451831402637018309695595,45516064608692549449367529447626861,43080907650892724086363831092516975,144160364656,43567685481380364176538565123381362,148459919475,148458936436,148459853941,44867027501375695995801217406474359,44867086978116139380684467528079481,45029286778204909359192795416762491,140940974204,42594209048568778996280188279068798,142014453887,42918648374063510722972253082228865,125539552712201345155,126332283006326478980,69235813992955435547764557420679,124314472455802132618,558093268712135992523297119877666956,127989809983096887437,8615846824533484254498003086,118693294010553800847,119053577582696929425,123125280256248846483,36843219267795729181776880734129774940723351,554523564621892117937061686239762585,554523564621893003380777224298436763,2512330770942678626097711042501610827954193378154653,124710789224084609184,125539504332078913698,4586521565243464228630873813984763254949,125539552713275218087,4601143073207005451210001295472451393706,4586521565253371375722615702271308929197,127125013299914676402,127989761602974455987,119053577583770802357,119089610778836277431,120710959421247789240,35977481770104569393566212642177212240468153,7991968198422224904444123323,2446561234797210524083708769879676845099918125275326,120711007801370220737,543652193074331871110774166021544131,165313915777686195891564172204755432058158401446571591964869,36472992052585609469737219363277668569782473,3049092192575986951805936803254530428999883,2940201835161286643497656928876364601333965,2967424424514961720574726897470906058250448,2989202495997901782236382872346539223783635,3010980567480841843898038847222172389316822,3021869603222311874728866834659988972083417,2308641085631612934034369088898206199453914,304413576891686011279253352534727825632,281815159004980933183323050765439998177,281815159004980933183323050757386934498,2308629782568803804637782431802339120912611,281815159004980932740529128797250001124,281811264752620426047860531181550573797,3941850147122770305940413683942,25962128096456232452716146101065960,25962752021863695240988312292727018,25962752021863695186934120842270956,25962752021862809743218582783793390,25962752021863695240988311486994672,25800473008111698387069222691641586,26773998937976215624573411356121331,40729594281769365617581106337093877,40729594281769217737377141439011062,4021087981043735693349764667639,281815078043705991434781679190300432633,4912454387537766925862673225979,366884777219143264779677210175932831997,368214005214928180652581017236213176575,366887698529965036138594132706239289601,372204610513104699630209360947360667907,364229242538395204392786518585678600453,2853042352466778826667104043907208446286087,362232479233896059224513885464951625996,362235400544717830583430807995258083599,2836708798854573780420862062750483572136210,2814930727371633718759206087874850406603029,372866303200175386207744341947194382616,2891153977561923934575001999939566485969179,2923821084786334027067485962253016234268958,368881540523642409947949843296659806497,2858492187249576219581111209844890288068900,2880264941820453903744174012501749903202599,4516284557057119418480484129065,212681753306747125441132805437084670252,730414683503842707470013374334550686873569741094623534,730416145139295399929084812394907570286338637953079600,19784814621235586034074881027997435173707641647081298234,2447661063330048512720323292452462393105861654452548,2407469768303428076839559611747699690166747459066187,536331906920241960295551676934101324,8533844406189608695457749329,576495772311708179106422151288789330,69691375927705657841269740214611,1363652269184005552334472624812830332476367926582910998359939417,294727503436113436803339971497052674157573151071,1807661689774316348168214275873845123881314,1051738321682768973371754,314843668570594936916512836485870082025596557682,1372490428427429998849953416320706726790240043048716358954097012,2554350861391875654152300898329884454935702467025274,565379863012743101186143503030163835,528804597636741116658123839063038332,8151553195445514046972729726,995061853231101384694149,306725816185460810574775086749248808765686126984,4601143073207005451210001302069521160588,4601143073197098295116248308012542859661,69909257002875334939249959606671,8615847119681389467405228432,317876188716927786579346616863273541070505810321,291121621600943313329662244648699140500,68344497162750221343874805242263,20179914781708418315411874983596610889367026934409697689,21332309919940352018181517955319969715885819001523706271,29856974733472189069246165476153761,317876058045839865010221306329915910777189341602,308643168439996545643658259551611299147628517795,2308641084900990620323822835560223750756772,2308641084900990619114897015945594576050597,1051739150345117590460839,8534839054684247048303483307,536169211882473992611026943523461549,1051739150345100408494511,4736713131391332170481079675160967387568,36711272116292291327267335252883876366883253,857411727762561820071517073124362265464420627433651456664096020920,28558900526089675608296515823442361,168648703903226312011259586977561090500301923130963572922810,28558900489821163078034899139008955,1017796322570415821774348220733730021187127873902844348,572681550304903623136531133438466502,2414407931166988277515750005130413957260986495900103,2414691418239951998797125207184785157957817412458954,6309394416838585098350773152317722372317112424252589962084182694468048,70580908382810644895949970020819,4722649634814009722271933780220228704725,40242836246231324307301269732039126,40242836246231324307301269463538135,40242687687381390667784776989448665,559878120758468183801602772959042015,294727503436113436803339962495041566187311962597,38944752140167004341403877785999847,212686864563100137711684613937781185000,559878120776602071095822210579634665,281816538684202956582497904739791149546,317876188716927786579340570610501642094374197740,8425041082045989695397927405,38133366595321380386980485113420271,3010980567156293577258751758876491555903985,2308629782568823617723482925987616550820338,8424816769656296485252340211,8478009210553350222332926454,1038482426519775445096953,20712726762441417135167315710054504161037776709543369214,70580963993399337960810026473983]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 32765783880238215458770385245157972156826767876875335062933645174682974988883930518821380887975625973234005343884218466509782679085950488156743194390482624594037094270551441923533938025770935291733259639815206472499379623100163069103557693685161737240362401091181608112221031760176777132916960313589478412252435876841251698899375721102551454699916536299678433538047900811608499322099680361285921533440141457753944424807655997674078955994238631204807224485095418081785121719134504440447424027872892006113539079270895089299294616863180932396171585457190565326889018141694795310404598330935769612856942177176565895954978651502966485654637229088032541886437879864167526473977582799726970036199051320367276809614221631622370805767402049388248659049057077045288712359827284560083285238457908710789888493370102180806119547218915061914031308176575769779348129722317737267132989500944140480261334387555817436310506668225538653641346310883956334422680485125850100001525944415026338974562000210950811568394126018320818865552032659847295104467865809138606339477536643837721703450268051980639105025008329007957434790510592571587229596589340174279191736957874474638918335808306101958075445495073628245244909857302206852890051078184586254157956275823378349476011782669569228773480215354316888832543833738030305879761608825378480958759678068146977597796624175257041031290331179702288694006355330274676564890892430004216530367406521190134081106853248719087662851070958271684475133497882710128747990662483320852388480450226194812592707077024164301015208252299466660979886840235010023540839667296195373609567528575971240043100699529900553565320216568887337843152205201939653067245924974281923247887293677093301644445526475022288256810120974798020757451106627073210434488155381722610935246590016830033039570350217598830810770978142939883789218470481626663506390589253819470945512587781780032550298824326578335971410396245856249189426789235090393256895955859132581365730576539347168072067601456597507245080797786762182634549536205964429934649440829807527680512128375655132200523547831334854742554660904418121774186645833448545012727054416293524107674255071111434062888150768564899914719162073635828704069941382921663957750622587019196471024763774736872527600088716205254196372840778635013631924923177671185841409692454771406060440497445700977368104064717212722411092360547109548702076347887526234192679428035807167051793393149225300245254159350332155784422732030109274432047791968061407943197131802359596818168077847579560642216838012753194586503582440686879889749275201413211706246547134649901486921051059230993734026043924117205013147862339912871939487071094421845287849946314007315287499345545311669601470530246285322455743779780311590905624440770658144323846299576785796549711668109287683648211331371265591909232274902480088114249801794536656779686243339612637712528902489886256370384343365603972268844715351334878529195605559968632843466606076750197351089929484537732148717943663817413680664007321453915836649071935395258396853854523850243515737815679384833546559399179275886878478914675203767529423513546492018972603339499207883647136821133040481442333401305672111678995738328741904762954885714474093363316471072380708635588425616679408835372276004427440063246858169962428496332168844919913947719172033494018106737000441886917589785783624628812999043936694870998462861763712244765740884963492080260741971854126787368988474232967032075629219279548783754698014146492887621888427350532706482493241717445939341605109590725641330320507090513065898481379720550023811522269350439010545563378302014562909898882445763354003561701405921921178047100577346162460528490260733639289650321376020157366445766740277510801741859033149044739511565924738850246099080756713930052799150877103254052442113004991647580262241476003558235853534)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [180786690887018713374651612783545031176,4601143073197098299838614790882188073490,558077341935084575824410840937568825,529029348126754341461529853155187282,35498386128768243020105775036983961047898707,2504638410930255651633488937574980466612857,124710547331526498973,223578790730500104735201184317430383601553748896994351634492913236247178268367673965990927849855679,36723439874639132944116151736528685927078592,36483881088327079470349624587129402717739714,37692564055630341990399714064117582786501319,237890386253225338166737899450400131600278217764131866238042043948131833438437992427206158703499997,70581019603985004606715928287970,857411727762561820071427799354201999450374757195412060928041360102,2504638410930206119524807686988434405169897,1041729107541934894619413,25962752021862366913267822138202903,1048517509358860717890328,69909257002875335211928843459354,576495772315336434556851234006440731,165382180722250952782516611217998242064680360006034920413983,38803245693227757678421519348375142498999072,8507248038050141200851737378,38803245693227757678420338630653635521321764,212686865177129277234371782578858367781,4646863663891627600460940204167673256743,1948798044186421970261916872297677878090872326597398732190337140467756185456178866730961308111901662007,174235018351640168589523038835867598441484093300602265672504,37403100767231881279788628933221180,69909257002873137187027163323197,2532094848953436294556254484953489855104151928000855491985282816662135285095001862326026401506154254778034801789510982627,19721992341941900603467062111014530974938957373526612965,37403011669403698552559447717485543,8369173125208409307160058861,19784839833922889608032669892893328102684510696874548209,3533906010545291147352203409080802980278653417318941608582126698448206256906339187808017396,21268923138627950267276329494016416511377334763762228217,399949033357630565712317875551338964360769171006440010086132548983320539247761776811007]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3017967347843943916270291403928102395814390807957622998063368935233010572009945571701459926298578746415323479445999075312843967976678120124987728628108079882940846028024812144253054317380968319292770635665561783197201349715046082485177416250552108656507433326561525104768492309607173613002636161077510108997290799308175130238960748104646338427284623974960380453002735317204245388686045056637387482073951303019497577585534528758780468204251111368793171580979203112337749298126315559663139674095922647533642777953848252022728936570941783290068798034317129444879945659963159761288539407212000199078385431674889820432687332689459073853998748111114959174287386632019965846569127942556037642229444004157163078038602690744034634495673789625892081711645901735401747697771018453234026483304186687080140711931044593508333573048652485066744635537164924598143479087520516456316631618818883117649360452332316670189837217884611135298235648845417078330233295430903468264267474161940097878844901096209126758910823844236307001639413511412441026517774691085056957211498473880571279472669511124800197497772897131148908790409358837919425565515434045061063277898260032610009487215221019549478930983759525714204637845814094454050282370363229381049262031018689734413707002030604258787711873093476643733162495673093708282437805082254621765315320331824412745209759796746035537638399964876223310162883168271715368533192364089121392858942284342162087486722959849121919987911511625503350365650311778479122233751584677770802930179150176884450577451209188272239704748133646620467378705470118292761212350522806712721417210437441926124655311177213780318301497829435146849386637767194681964004402286851823918102793358185672449590836020126765912732730795850172268976727378442432434355865852022506306452235665530600783720625140047339395009955766311735067687263089390808570454894831969084159880757314141943349811899563261532959757511734138789098489194399733086038836024244488274718031725235779531478976523158155415592966230368935818181185278754452130456578808282319332707943029551706872780338862555965474915756663898161341157664544720153859191355659297541995917662166567110310188161529611742872439654273461197670522467384601026671082357236736111913403226230645152013183435666033430424281988243488692679593860885486606819052843680118942770547437168229890094268878488250797949009465523686439069327484304898021815668740278267571646241905863804652346099400086211435251170375085577499793605318627546965081973912815659139186313722904165872651442910852223396130777836796754779590741092233325133795724108678102661644993995553693132449150230042137613061363412038220885770833135042033526158048432546048842255502925328369980511361180557783262115104927597431681667110976227997298479299327404464552932774731506456576215931039611799097310035067221887547404043827880629286516078601493942783718444502771757013608066140485620781118750146036042365927632)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [169752217435575359617521009197235391345632799027521697389645,15505821482665420323825300085077111952166984087913375039908589008132431650050822034163885402381385877003369,18912387773490684600974436557298120993891687619,169746464599756843490643116295097513834679084853662169799887,309093609491386266425324033807799054578143545898541930173984718830827060098322360460983578170463311719950996199283922,27585225986601521151303505958018259,329669314529093158654852810641228864724,25962752021862366913267822138006742,424414304837933929823512553157453299322939156783885782603666749390995427124502420364519,308768000409546273563686321702556813418220592363,4722649634814009722271933780220229754095,69832011851405070160438020745037132822188890654663073364563719620560996170948849998527109243941085505373522343431086644505,225978901399467791160198382917081767194,570911811031784087796875900380323102,38803245692984348953718776664379711219473697,570911811031785120832558426624695587,4686872443287636227615488624350651444566760800104622156648504570424160888308472472225402455916202721281721096941616696208608304434,4686879797535289019131151964408453309144578891106720134277069112142008316072899976189124761146168863114265026393850474593469439306,4736724327756878534389210805982197095761,118693197253530557778,11374735896390822939866802285159752443698978147,2513356829884439656089631496807677618883358725348710,2967432401262328474184094277170315615116647,24309206231140994860522144947677298678273252712,51428221709605346324418068808339439486266380314319786287668588,69832011851405070160438020745037132822188890654663073364563719620560996159621677058660739668497038702099823066971717606772,93547211872566346766082694787761978230197593415036,38390554511962725937144113157294098882367494325541170133035143206423946490403431827089494360411575082030103890626718415202579690659262,4686347399584441814350413440316865418723493776587074332886137226041169551618477301343264368911912046201535350002429284513176722927,38390554510805656062421346833267717091444411967526135039955182218038144985894160523640283591011139787605103407316918856679759024332278,97560570023946344231476422552569964111071309205055851379201524124352138894419573929906666645340356678946757213988097391510244534944673222917439684389974575259135]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 601963888455215197084115940676395615153571209022464507839764770559601351964591708344413204886390999328896935095070534959274842794601466447328388028317055532276988979482262272922664979012541096062912546361198881279162959194354411564222285189423063684301539985625510402504407016028671423235129307579539235445968999758970383682429777581675660956377938836332301077447097366518097127743060181139127253775207085502672977198535512099243784562978546004635179455603201362016572082266667255176009999012213429089181001401129631246593630857287335406309914417581063899832916782330808427843146252519774659698463194330025709344259120975184681025795395601165177463978936670100205869363141571878724916988371724657013073654127815529416928499639328824653055646225691247328941536764639372352016728243198800979870766435348705586231707488205846124701639711052921877895628871912441948671376838096759814481205216426452305469035367435060295298200640235759923566947292955768850123478449096958115862296934799154311075233856915978315016210311331220956528012804748065922986409491691881154731262019123003839832705056191100855988148824749719557869218336107986227906624971020752204292269493843986962183303452127273329335235968680515745994931406797890723387081684314243741512625164299494035621092124948525645345366943510415008461879342711770929840861147910529624570630409508423590418383002833492340584761514419878722515718781836564173877649524345115052762582907886396682527609933239256429151796616712473489496612676791114906360450766407789480488702021883000741659051594081564312970892402808167308916812530151139026441247895897463306106291200382763195798646358770748986164372117242196987891195444901285441551095276506674266019385531675059965588372787046396054363441324469045346777712796549944441952602718270397002708457621509592258528997250343642939372327877185039617528474297918198806328749649881505033756863654363911832671880504458969375625207721738272816667698731061752546377538564110093979019381847089499349545819168229659982170935649134551475236111779202208707400537318837226766676888814828445044362159500071798044794196278657987749524248736390464131095859198633835216382579182562770563818180795765739547733051492941334656885100638788659173029599329578179990742550001581671628283425158187487758742007574511426605671303727442193779494823399483453802892828782985864878971694950283606115610353309646887841292919576329007302805775965207120458713825625417402759722043287285893454055093946505844053182207250059542549746651295583782252311638303543337546873855813562612178320273297242239144193001590162795345057226507936197814147664414348159779109453005046237211115832289691804023466207025075999314024701272477756701492818325777499890385474350926988388835868111288354994239104440141711198905680075199011668196790062847008681775339219461781323008147640584629816962595240117674952185405098621700219132735461)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [570911811031784087796805531636145841,570911751599765191739505286534176436,2579199332930313723220092981666763788456695495564981,38803245692984348947671785824559403101494969,70581019603985004606720223256252,27098418445551757512288463173426879,70581019604872646338391249362627,11691082462549100160947239618256936165290120898806708897330891071180,4736718648513749867438674265843366764240,69691377136631531492494957649617,2447661063330048514262043952546738483290726034415317,37731153502366487600747562720678573297477404752983585385062372329825386031821435464221607823855970996819723394780,528804429274477922207199184665288415,25962445012733952466680137309920994,1048517509090578805071587,311810386104683416773501146569926058254933204714,34400759436557670040780546606636783,300738741192617592170421143653211075090355166962,120638844651531345651,40242836246226749388602029670440692,92449122890397352930794308476276169357866535067387,3021869602897763608088399082635996689440509,8589250751613829999698681606,2967403818965572450595652318522077415841545,770189748149241345013522096981163620372149854880506523649278910219,281812643986190080376190481306280533783,93181479624086525072266518985502425282892467150619,2314082280026759870725047651201911092256543,50021930196620957218560008891759213867010840393587260508086049,8615833542823565050775150380,3307912407461527391279371558702,536331471165348131841694912442375983,528804429267223776993679060678844208,231612120127691079507094079187005788977456932142240678305118903522222073028438,86238410063006605020699875495496520459366093430617,329668097495413062167505083074109415263,94768242528,69909260629505039908664060518242,6261846796260341797690148086896711299391232566128732455730682028628443886886755,8533844848983805534307721075,5496745160676468170803675406202,180786690877151461277678867228622462844,36961719940942299985666759426975561941098368,1400966981459778287691207621331897526333153399470661507,7871414958709310950802923951620280750800782463153710899079,281811264752619217122040916552375869320,111085526832618237363735417769863255645050247288905900257189772,1676255429109109260498482363024176711849967727086378896,281812643976286560061907439098766040978,29856974723800339592255804840255380,19105759526921735017979116801060927240907888902925302287465520541389365141,528804429267223776993679060678844310,3169205088866370713557492834199,40242836246231324739686424162869144,2967430406040942752696154964602677319802777,165332868438844990516049939333100649301861753568386806292380,25962445012732919394957818661871517,366887130226279150138436812913452687263,578199712603116866558250497722916768,25962752021862662169265993644679073,2706051673344568256187119982858911325822882,38433064346607223384994553680562180223672229,2918428407213271075424344846087652191412134,70581019603987148333339675500458,4736724327786591513478630894235364532139,766340221607835540268095582829179878121921441454464941,1930200439218148176947663057878720684682103608889483567700793926739026676866995891893146453011761045430,578198365717096877491844785788264375,8615837084598515163938791352,4516285765982884989921915051976,1948521693204406368595590624107889499998307318100591108341238818231536431736715897234122986881720360907,2510084923373220425679951425082609582055372,2749643709685561103958167148714574402920397,13364112482025311994312601148992771479674043951560157175765,6323361343667615015867643215295269946393622967616699540564809229156883930128343,6364974125737275523597989038032767163278391868355914118266489298409727711092698,6060115265792153977834368554064581030883454486853407320756354878013893924462562,559878120757253355600389289494290407,4453598765664891634013419923449305735155,11388272706066968009607666593566236125927837622735010759249863221247]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7009891725112689049967158128221827795784010213174127686931530900356362796981850370056364148317621667142803230449442042430693590334433241532040051271806635520431526539150646783584314750100507360043921506799377039497639016430005705865408923563909755975166258382783813964112783730594754048870965476217404044249286125673775659306967317854123043411607072161928109677321833454313305762134881928398463363792690211768334831976914336514432502096786746335180277419226793907522319885305857355607215799348620103612955705453285800817738030017277456473848848574097967707964650375283627484403620636542867151258492466737403884190759726156774918266839548583381101170043441257022150835496502167383524986723908910960907958820481949857770836783200514133006965204402993609132398657634051217056365331336382172022228487814768433425510735742033834211724276680215244991433620653701102696081592274424052216391742125702143040253115081018624963899778040872585559647219005131993331592732449962918794221017627540866492722228801980969864598975248345305687227187566991213864612989653027659014299650618684248561338680789309541193486182412513505589538429230171834493743272154610561170017761414496678066752014733892572170093014580349159241369152870960591060443281020393214209285385644749844125001436875165328472898236616165232921466806277456563645900558184108280093127253881780996001614088728472836669867053786364901985754345383432257158440888016326433337627177635366896552796054068415445896538442696003716210678982548431878162828871843051432716556522763566334014431699162474657773391164475519044321337372685264037061725094023200483114250397707305092871814412077353238530776734168659078121614151545324180732692578670244655992031310060497431590438654282857225233532277904993291914580979536201142470496667005482645016405819654003078107842633615867930217736248133528774259485532389148359018806924073963131880973966609919750560932902942140452459074794085800901035944063200674174849832915200876484533674220994924729687958507338290362816770071492129677301308182989318689501181810522234079313748342907821086441741975650307840504544931802279883777556769642037392132060071408556020238368850735086975954256549971481388287118118656990434389397818285328168648731837872613535125141004575158853031022829071270522302331357782718402342091115640026296484937847293520606475277287177240946330958603986723123795419936429822836491978434127774831208944479381722756710645415974060328349193229464908372648437330763853884531082860969438751673622261776893587465971669896828946660290073029767165142854110408089550658332179402805856561988852302976453296326693881492320573672536289910715538735925703109830187258884016635677735631899678717916886067442391796086165107061924696287559063015714913315436483804608103112806318550445569191508481338735480520808828138482251033674349524916963925137916261256859771228719476292438578637487835550294819805792576688596589957380193473800799273762255276335077987842481431477837809316160972321513826284748203400821479707599630325247888013508336544819854748598226218146497373654842652803330373806698986606535431187201840361400474971578785001966587876152379977943932937658304664834463036489555388755087402113138439920280022971745727420)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4601143073355558255924246935057416069140,93547211823567016050057733042921903520351226273819,4736722380605930410362078749169836007455,25962752060549764136457824438624288,281816538674323615522476918064152846370,3367343201196612512266693287974,766338759793916995195297696270913834044454679795048487,4736724327756878534389499069343697641512,40242836246230734317731287641006121,745381921771748464978691547244665941583890739371450411,35992595757355269292422948273187857344798765,8424813521750158885031616562,2945653000470262980729182219026523562549299,3049098840014228273622048099685781098831924,2983764625565408088637080175058881602232373,3005542697048348150298736149934514767765558,294861819739838462522136232408416837793989107767,6446390438482253600075888263219612390574155934824954110430539794746955513569337,52141868039476187047740512287824287165412992113844886724313704730415159120721190970,307796251955655624590785868737170799366794747963,37572784662474458887204366086505833429835839,38312214258677607993025849657743033727033408,570911811031785120832593610996785219,4736712725574765744552140082931889709125,29856974723800044570451415052886086,4605853699019346630950630214926582749630547887203400119760628598249147212932224366257934949136001171252682823,281811264752620426047860531155779756104,25962752089563983969351706162405449,29856974723800044570451421764788298,27585315107403574456169878897958987,34401264525766285732600836907081805,3169280052007283877461758484560,127005341597066568571025618568247847595439350895867283370515059805555043787905982896831811246527629654510116945,127812653109895073743112627523394182198599741772054518326070691077019240640289129549272457777222393896177344594,3644646609242095474844290687059,2521466940747445184735869475533181681845990113255521,5899091891696501270144166029389485951111434522928158267223619792260402839134306,2341312180540010392155246969108659447472228,1038482426398829167845477,36711272116292291327267335324941470404812902,2967430407258055703266674675349132964372583,124843189705146140348944861348072933474423020170728617154526755458102435327261108003250280,69691383182590831029883487756393,356253467677401254324134727081488982122,3169281252668782003083959246955,291121621600943313329644225852143149164,38803245692984348947674147368148181741641837,4912455596463226243725028270190,29856974733472189069246165207654511,3307912407904249249048401256560,180786690877151461277913056612027244657,1427134089666605408967984734474746510683317766758498210434785395,126764632968600559732,69017936546041208619382311559285,37159860451945310204281440874635382,26773998929513734887185240662581368,2858492187249576273982920702521973240078458,2836708798854504455778662081439691494760574,2891153977561854609932802018628774408593538,2923821084786264702425285980942224156893316,2880264941820384579101974031190957825826950,3169243775968373949579543355527,317876188754146332789906385329441914867593814153,4912455596463262281318677258379,3451289536471531934941834009593263520082806209011437215999929552314511,24665952808803056385212735564969915102562197648,8497326630018140506940726095202260331063079567271241415784291175394729847843155005925833473241930100933308997852831896,1418091169582039409928548639903269593411019219286009037665968282,28558900521253972311823613499908252,201698422254367510772421051221438266572273149386910,11247115250914162647683780910465910650196895741791099633777140080802,8533844848983805534306934948,11355677373493124331369267107921610742769897862898799332989686620327,330331980821413756529570886754030067880,1393956765624632967168042540991189985009837,1071090330323864496357166925982767951731256073897491809603213760851431439775094564270878424267773424401845418303662,432609954070112092352356138036096920020231456795518079799326719939095811032226166055089,8691662554417304408475260305605671081253353564984450860586493403771728586045555202351213227674277749834314804000563383,1071090330341788469801482590854240891635707185805931600014854444501090704958184930946605595934361260329225141985468,1071090330323864496357166925982767951731256073897491809603213772825515870910522780420451975633606706844932897874113,71879655312726707025409664077513111310827384159597741228600151155118758674020042619166752102391989101816170332660976165064,12848960475441717924639210000659377071296364965872558776521,2532110859325385016248270863902849079044743762718443183399535804964475970945207407053757339213980449735222598573504962765,69691375926674459633988532281553,162077213350514486048866192301514623965857051731003678236882,423078719986291304052852653294444817748280870543209161597239830436666314234040214986965,23640156571502753425138049059423699214926979291,394057793356020291791249183693860427616578276728213086458388336758472695772321638180505179621996343581313923035537645,71879659007115891579729461454188773389188299918720469257128807735765612542010410713772007406641589717091707349019312365807,70971833087706938807595328167434637100109416660169495895463262480797693603564320883166886834794414512132661462683369971952,28115295388194128094779512064271767945798098537848957263227787003316119488825813055900011831539,35498364861120310461451808576070996562387194,313898260708782545712209878884870376852080664828,309093760201832277610567799291549172314333465684604342464560071284397788455307729710319144472233721910001835798798589,20908427133701589586388321204710881773400551751490957505492081867840894522183312387517045530781867813937937511877215363637509,6384875891277244156981713656727835928621003547454918568475225913380619168096518,162077213350514486048866192301514623965414185758046573142279,2447291985643092582721427935853566428438197040161034,104664517453341606433042784338851833031701201036288571394334987,69691375927707477293315879182608,1041729053478947349438740,309096015041242315787660543813079135516138493515528418261628891127984258454239714905673091516063797981097606279962904,1071212344503995057480745153894790039150052671513301680526391676785745914870613508277277496047480758908095561834777,3544326545642673713933179394679764202013601012533737642669619944715424512417226754889982237,8775354541516768890520360203982444020231849504100773661903498459086415335954725464076631617687553690461748701054476599,25962752060549764136457824438821176,35498353562520027586880086553607694312382777,4762839094584240812177581821356137505979474848700403450543091561524466585089780624824301419028763631004329463782734785547891482938,4762839094513631184858705260779712901593193467399321440940945872344824433157227720426916290399908958842830709632186995810611863867,71879655310321542486084306050910842179190946373028896333298777616936262124599289887295295594780183308590670184726418006334,690804152284043078263789637105747094440903437206581188731432428077411153701415181904711059722963177300229912776515903,3049084216640055236460821452539610069573972,1071090330323864496357166925982767951731256073897491810206011746742353710071655257166207789602098016206717280428390,40242687682545539761317280946233703,202063797620144093536012614893111222871032747925868,71879655312726560228053756752976311767932118412854086427859254765912203857730535607817333030620938930168139231227942117744,2967427747260402916223941404964564476469618,745384844908838507618057089486756044506302605077619059,71879662700903629101798948335002160381140845329664707012264137086743420699334631100882816255799269408765522372108608446838,329669233399483757972621903179025916302,2967430405716394486055687212578685037158800,24309140885626566414948165253199162035877814673,2308629783948007657686096020698923003027858,117296702050541110955075405294264974621119327871383,588904084565344783470375299354455134554498477997115067325873589039526753542350496515068887937956415075955996072223312349078001,44136910331282511389182649236365810,4361208900523791287925421614487360872948,416363076470786443451978535765836623614400357465175591302285631993,30506011840789780536677429768102394,6204248418865795911825323211079917295858822420565315691005,39520654184055653648824382969183807289068815541335921280310851949210865849582269002255992317790381543543860122165861670015447890764287]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 19298116049634262082029272478839858941802971085600738583661928082889945175535670124582138282021650808935222487245919794029470234196842816968970383563275859143561730334502288027788108660423951461902749553964650667690568712588764941286453297230673451591633782350847261443867072176519507302227596689066359241596154647190732024823946816215572896798257879247701654717610251715714139612229371145564359868267540145132822119770142958001678548824667604392243987142968559708922249381829646948405314885088249638270713964218649538140318154452653292225488384703086592673780824280835110927031970304920582272162939160403060598371501488398231277177129030177642084941710964827449932445516879171773786988785147513540482342800574872832472113867171744938831250558213460269274365880806511306377394799738809646769931900280177180498393806958029905707078472605040062496122100814944411117134330388400736987774644973643736491501750652971914924242176666849478283994643121912378913505824541390198135455580903259174719797804631299291093441120252157733685442787565583827276354863304643966079347886725802301477718229556321601351370791023633422258826150754776494470203652479374328886983536208979876055378670068955533283667722056655157824774373332918147406546712539681018813100310042487143984832795509012287244419741918291071362898581145608460833500254256111898489064021269214510815173990589409561817370061274085452856703841051550796816773065213320388176469344161872199946561673443720869480243365385695281370440100217166323656298555633191402718663196139538071276735338599017415549642192048173061149605650287583966775197211752442485840805970973813213107908555804246189784277038002579575122755952344817851610615110393273860296671538143803720108220591873235281972434902163476995305629075215359929232743153171036718027688640498745936055853078135332840679743990773347234722824858356177506676282516177967747964090341875682654645336773409759413657822440939078914198461067284465193860077826887522422376307497895182852380308492125998264084637499931929036475858533001923230888836118374068932976696070907458664691747788533044776827674021251248457167210241354529475162261779385624779140268820041506262201238732364481954971358433614189455648402153298890484574462769425412713219201654597642822941365696607057696517535810430931009301352076917010206984060583504865377655203041198441094552190158121602610236188518747174408876777116386584961764829105971751072993878668544135358875383240002963245433463143675043546206809488299839441971935796053593172374677381129052546939919170498237156623726191180945587685332969094951871985338661759055476528153566002535777357130692988177399734093535656708734872862296663029006555805310443968972780792011414324880754987087693558086875074365924765742585936081661326794528781529730182570418542794665765411435868318631123552935629081562626665824415779901999995192687378998598441889625414138019941568620548458287095521879053795482849365818060357221196518040646526942091592874619358004600447568350794169918642888877184912938999098442992260490153510152751850344505919325474495769467955027122666674673772978996695708837488000517954181074785287169827289103433336138418503716032119268265336747641391094567715751966511688425053877217083589962959027458927657584214162031504551564621460986392278311782674527172831143151674341265549155250974700947594968393613809307576)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [71879655311524106425673554574197785861540386053793085020318183249312820300018927238603523829593361916091605711363099435644,1071090330323864496357166925982767951731256073897491809603213760851431930424156039168997630546059384979248298173320,1484772408570652495742408492270345303673461647234671497,8359164087264713815200966521220558346125055916090741525511464175020180964755631443732641581927446016787669261832266634,671103149185845838657650117055675287538363567571348465397458281375288292815666576599003926595520719479826598781363083,68258453331945860249815168710486818514056437589999986677040764061342286692013317743213139781241725200392716164834833572748,8579824580436797481007673619133276320980215184789660885005269167740167195656941141617358457819414947781604858730226573,368942858134803981776949590622571327217505246623975912503452164173821823534041849421361194052524877361219986106184946791091381134,379096677815422200256851009753954690389269542554307272031664369669236696487431591693236100324878904136478987122889305574644753295,8415808078533438019676455679606711459391532090340430728275961253187716463275221260025118749910504602026056646620455824,309093609840020453503236681614749526503672209450467957448904972604221230109283258144530314364934089366010734510711697,8579824580418442772845526513627758081490956783930454000155431214801661419465329063316123749101596168017598955397424018,666177898411296528756115237043157335812728600162540284563964744699757577594229425272577143313660105024725770282574739,2532096083573410018185771411796370819599019750888278773469676103961789677278743115016128766530879797695980156132270384020,671103149185845838657650117055675287538363567571348465397458281375288292815666576599003926595520719479826598781363093,13986198789709237425245556436997412645107558025869370420557545385229163512976770285195975605926553517322158247380132951498973977759768294678065161111,205805612666778890196692053662256461597406610033833317020560295981330744349069425769808560645480804987037064581959417532949745114439523345304,8359130418558247169527811497626722774226486737106934335197835870761890151744881167505028080789449620049274788588397465,309096014802711740490466573192922090077879746339851294451635950283730459375971839734424869623272171287956746456376218,40242836246231324685605836648915871,200601983772383734989459049751810835769408929309600,71879662700903629070441975131831705680355560276149707713219761833100603907625677244738127571027216329452431588011853063077,1071090330323864496357166925982767951731256073897491809603213760851431439742423469362480977027670750667214828970918,4823784324113870815419756611583519954297550617152556543240867691532842547739008057307352065279238991709083242180933481930361512879,40891863462119040783928672781083569,37897019305252151023572952668430269224553984396592676574984656735208918142878678886386198044334422225063978252342046581490984819991476,1381571089687440947047596864389861708862490351199784907879588792,71879655312726560228053756752976311767932029482719306896244344967955454888475347118039786159131496837342469734291359245247,581401256672967488459196099936845645460147723584772236128845179759128955971534038534200878418028380125422594355819236858897344,2706087566719680980634855198963308071855041,372202663164069242732033835730715386818,71879655311524106425673554140296897702375977854837736962818194992110070880306044586958653507567525042995137655275591410629,309093609491370586298084148052470691883569778513915091284307451553279745094633218952581659423737111927077501195625415,69610099755814238225426484477108927771923933629830624757285421323030399703405178928244741616365404662354145515073777542097,8497326629963096540156964378923600629575829480692123856044252428425027715697868856899709837848249655658665981375521755,69610103450203569577102188744420501234015706936741659529054986035681026042167159363975427189095543519220166503187362194404,570245997723576787499538042241543647438298868073847996294315541569667484332748658279486640275816468595078629846031578068788198,24309206231140994731761874490338397657021391848,38433018487753313394195782588405443280937961,1037271317134167058124629440786572342477518247154800275396026907766726971289788026262467203739954448552664028521450,1037271317167763229257296503944933976686044911326624957854546650790226807804244904330169617920667610951738135258091,8497326630330056318715375820781331972824163391219574254311177408273926667131317231251235551038927270980891780589921265,40891873370475058345429379814433779,37731153502364573522715350104061363755318576478749400791541436957187379647972988129786792495607712382793296225269,290802512384164065991721669342482283170977915894,25962752079892577304348280902132728,212686864563100137416446630164515628025,24309140885626566414948165253271219629915743226,4209276636240164724941923820540,3005515444060717533113746789314000180847613,8774372437392076608853694025169528001609899892421932282364356413057321730449036470928604900741223647133485477681800190,1060869473003632774149391906425540756988117103444642801525895663469495170009048239842523719413269563236786852963327]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 123754419629225495811774394511090257326837058025263910832373761301523633929705140990958868637097553005270157941879269760233988241673129094902773247110984122973516765489699270272177191627190295592861805179591167624705371651284444602155704216959513295512940655974860179522798323917185811518172708805891719072235815244580784728391851855452098188188190632019071130622617202601585430938064009485623497820928162838363504836530691159630498759481459294507666079563498424793184417516994225591513864194957001409671551252843716057486284706305718649252587727613225116321858742915100526980464534235754575679775831262930635417545288969660586898539039484975558872060398891567920278035972478995734934089054846825407391138530665710499715667704266567631110796847376903823523732564068813667803861827344868651823198470279244796897962845181115113190805310516702337381190744465784642307863281786692235695610115199040796386393076177686830102695697160932516553730080201690605358813937550303267877376567527407948155399406870862934493388366842679755152367762011030827670656585242188449996071965741430814490017605842338524140831911333414059998974851108141987461395132807857208972587039690556741693551996172740719088779434518200626070443584352390345147220569496284265118611810196912095503708245538488791898611795896105754450466638166305821633810815050551389918181953159797819489762617442008060853078140856331641453543501559922211275628420224565014165225592746158746386019379013660856836860737091759536482221505065767188247965047979629164768455073884075728689937353920625635385035191215463793902176662926643101223931992995222921945387576194811476849989134198084920388804482688468368929551084107800528298142946144041330288599850825591108887580865325826825750972486982624793501470785816766124292002780056527795116169204510294736960028870357727974679241536581562534841824206949706478872863346806500593676573143257157177463145500779378087254640394529130040752408342592018272668233396219142365943923901853324263316319143244062669098579794826844585157782118656735229853956608414006336199086874853702249395460455832878741014629117929273977148627995806025608900282440445643845530240652109336193852167599391844716653259846931937282616390842173049820560766750089227984919533949959809631293706355590497331067183455604911089672789018667368829158911434508682998370023945618603732496998618207101514740736157485166041537531494037516332494474983180402682713913406187228246665454358773083378491274795041144991383105713140899043865091416404921140447283675105981985439402555893442936931794179987853895570452775741501291066328925126313799782368566459735663500284591935032190025351671372102096434305808516479247162170292542935105008262786767890764801876756748438685178407478440830903881092968567476192559602226718334497984011919355791171399898364493126327834096349985996848721005321133950309531491212078933170136445399832302958174423104537559229938216980368795764039789364386134143810105323300587172)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [129500668091263766375658191702336518187026013604082373233141556462808015877090254368011991432311446401481548800,281812643976286559914333486509089629185,42188659967862248089618601730745346,7989550346692917055403697155,4753999269073784558470430499901,38803245693227757678422257218138090881066049,28558900526089675536214732529706073,25962752089563983807204523095139458,30506011840789780194377462024152201,37731538859411092324079184735758216901841685662467193599957269308226208515721144941862396231683110273583184717224,4418382173257351185985220646439091552082174458477223106487019406983582113850334726657012703278839354881368245561320383914,5568285393234388017032420811717683296844623931812051373921738309511641712673052653663552436556459984941597728905350981048,5568289090780234029988896702227639348383664582943737812039955552431675459691254715542745429817619046613723245857571186152,1782617718697206627158578228564133667525247673503341574054314327511930750597667725987447089755098031597,1831010640983040215491076873106910781040066086089273933954628208679164822915873766312802835831581681148,129129401290129134217037589432639867772427692377162066426244491969793490994692654291220357858494141314266932735]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 8485126842700196847572784611364980947084443390760925082088233694457694061332447143436258499411546027185325644369685092836050572719178865552159655626181264321839995918936377931738018683243849594805063345946315226156203117949979762023774315008186799186907571918131161218653237813548477265678086844719654042745303928077310091584731434205175813670265501978224405009282352572241260564910283647254793631806479542083464664442635496702218193653555514973497763837270140127032821068303257940782397183496976824416069165806949008022287011428230785312936611357362296764330237248603118400168154208039855336831907637387405229441174788075255985786263845803902808458373485752398132912424985012169934093992426339930972589864465167817887606862226785677960193600503429580278253184221250050316197552991071883429719623798629354084320652006987065431581703424800550002645830209155771913438350488941900835249630910007037371426729122465700718899911893118237224480068387939786704710103299447222310586022368386730507431329022608721343471132763820867394234821493890466101987188277546242862506816211850580958214147063264915857958782984939554389542725419898323557586619400552023727045839787438661899460360466369698716690916076669931842031618983930572366197163405531448553911060194682170238957795633644926522717190765782951660161177437801362926239249603472710250657618040175603558968768163865563025439490859779969741341676213635480560057233888000766390298731426697760552886688075652679025727030338311317835706230253281701331614404135342754904227930209394967853304877994036834351385491270414195244573630552548341174356596201502394259652340415162222231089839305945336999764985614685430967773935147705390722243207684973384707336229965268872503783247451496519044413773799782350996341699294706704668646047793810916765181052713313409384634731676164374766482229005890754013619990190654925359667475933679183860706269150633491818875151790880883253329825753436655046964128476562540599355101912599019339901291803689742251881578171073441276935414061500243431722978294596270563995940785436840436508728581416748519181008457643293893638149343127353910239750298714402181360766795174405531988230710893884229619449499798141746988481194385598914709464920187933596025256338492529564555747842693793061954195926003787953623360616187160813057548327698299854406962718215288497423064856214580276152218016727468549998638117650487765322096214399495647859852494751380040714244930046690145512625725277274435206390252402012109826169142548560607316876112467571923436231490255806364833692854184893935804963998075454945572095242743289199837243709794244683711398038239959725582507846584129717717833611625437319665644726196488442338029627442567648786448423621325442174627264789840774311068078873871492213419429386314220807795641090802398599465455070659637984458057970011603972)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15239491498339330044315762774667314106024046230056697179679599917400605673060441368181,8377999051908794988913463272254762413582743896489959846852224175818669596782490131434487217759878,24621416663920423584484299976771252827415488222,82973918217932999387858417612009492647293413402196807628009492285954828461677988120382487417012569211806857406274,69691372300930018442830211557187,8747283107138433796218270981416618022900137987216589431610974394557110464619252661067394802593353454577258826903430980,23417018484318924731353970279741602692564363077,1071090330323864496357191373398544919401684880529539615623376800199917397391622769247740686664443202948553800525638,8774372437373674860036454292544401042431089650675201376332642842610863492289002233123787633894524625802791296612542279,8589247504806682855256205128,8747283257500203060527359282622035918904957825839390121483484891322342894739899218691454693680925577249690841906259785,69691377136633296910143003404106,69691375925493147428529279969099,38313243082525698025324901408893797280098124,8774371986013097954157911457650835060582449757368252904270732822838678720300519860748163868144740562070136572740740941,38313243082525767351176027209803820805760846,8774371986013097954157911457650835060582449757368252904270732822868611735423897064210016029769745627686303173177354063,71879662700903482286530551767254962587818260942585496733060455063108684701939956481674057907999499848265032539967913568080,2562386379444690082234121324991711710778392405138673379800506376387046807760132035235499563998402875520799718050189387601,38313239094111395236626066630860337257162578,2592645887387374839719447161849792255722291226893159430333486309386534547793363790683038514496403758416138241153182050131,216635810922409068648872344976051973900003482847607495458686815368733872373176346642310504701932790625010443617857677916876416852,306364296969128550541558194344515878891112839233973274088176293674095149625684006453528011544347033112158254187623479573603917513214764886,71657744445442048828886646044603552879366223189826880656714633690219473057646825654881487626610632833709574283631391778647,38313243082525767351178093281168873294505816,52808832283949230023480973881359487307157160253358248134780065107486188690894595929,37731447119466452721218720302922360352391541397671759722013814171573747961602779483823148497287796019750089369434,312791306084509854148877261185043588755076138255380444125803309896199855251032800843004784392213223859195645805045595,2532120709826934114868073933662871130887293070115985050051344728282337563956003770000375389858115490074946471547786864476,52816219448777510499701924799536762355127275313584330264018973029502578228566533992,309095714189218585641570586868023951236898824641149339043547873306633853731144368684173853025512031401261643753170876,8028196493668877504075377135754365738413999016532602051661010480698369065142295858375953768288919002410005048917600225,4414224618741762805993659755442613158915794422022067632565864986891970563668226574651308067557041522406134362562693546935175981055]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 553561339102170164892496648624534257206146785835113827459399261972270573046007322828481230898793175989578898807052350725573859154525334381385954020122852709038563285194955172105906692871721978483965373739433583339032228073610330843023012280515763709106806472318134838302468054112309819671084907633603100884817791835852244232549535748040641897982837638682368931473949909617569313635374855331366106084983892369447726692876153427097764735004047939024103885057407407649420411290584943994731118644683010696914400316649001043101810343929403448568594381374599731822404307364624435418136754650351476309915051153049875058155590562875450249457494384810885692416190986544879847264239105372364648160594864444187162747791033126050982709137508313446554157573473826273382702172680060886365634689316084969230041206507169271459271044440395549146900363786782990280848413880277313778134993675884782307952318698884305692290812003707121982086575484255372387161678803832465453543237940554375148223966646430333006209327615655600128397644137784835847177988248211157947662416158067653016987961507128475406675013481749634463691055623151207476962803657230374064228201384947128317594208563081248106214651528459337992305006714860843739138703421652796681293178641960027771245636867344269966689612009936014001398988697728622132553064404207639431284166449978482719984724042603722403572268802062216788512162306984660372431287232855583608814107185997485783747136162456419180699113265327971253565237835165731537484972695317970302351034239253932004816974107336365404805429961177540227925015091408758516824847321794452298592251704946235647740461059971188535824555153974603078678771998076396163655321206457923496247560645391092352862104291575817572150249029769310380332939582049140642523733739925652674854607976630780637472875943331826415322257453261810641728373528116602476538345906700403181909096242847808105792232538081771596043462905445399707891159897277515815216152510780815565770076002451284509762906618415135396998022263004700266557086471397820637338592818656616242969036985128236362921335596068878656883092082062208151487811127283128784234977003206434111713502205024458733095945731691417210594379960394571183550758769472243684535074390317825531202225045752245440796664340586759862722012404364223293382061046089950715106735896811394539391825181258304469149173293138380262337367387896571786115210390054685624965432504762893240996882614288495480396624848249931688269924099185981921298145061512781822736829852956162022369228134119159319225958513957006222752667753809492141693789920891877253296434845756048384983052207007647767987630723679008191609981243500119779454990417713404220116165671855708105939035992119475836776577539596615115594581393040952850783384490186763163632110205851116759090679909180959601398630451743582789067065455417790805775115759430891681551628436350778721981904185532418804546446231608302664449897)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [564775077706475740867243186813282772309565538449909153820883946252907813764596416410049099628656153793333488472618666219907078,4605853699019112978847088635794144165300314363683235662316843664948022429101029696929202075460471094658574466,570911791224741243513593725497485444,8415804771785481474119270811218031180004997545379401865361583297322028545924913898656430353022314876271722777656010885,581483918932270104819259583330764310280047773186242835045152441963759527204009546399986828238610568214059951567079733433837706,581401256645875452225764611929717917554218975847862613318606327015914632256751150129963472146424455558406508274447782307276941,309094812348866800489611077307474419866233490780262014583566480317503185630181894268672121047070774998313192288004240,84326678745610727327122758435760106309089294148172133329636372143380766079501373560500018440753597940819480914069,3644650234838800511252675733671,317875519016634262137117766401279812875850492253,4605889540950494716945644568227827191454045580770478481691139425240936026480756218463498057126495841606019424,37731300335555029356641977210385061018827330417512452952021894965888027198538709820795432016100396971706149874018,1037271317134167058124629440786572342477518247154800275396026907766726971289788026262467203739954448552664028522851,588838136294762892824261514535531649567059381554059082070282668241549833540546959449176784524102638705157292963244460715649423,2308629783948007657686391240668293463550352,8774418581538372562753613247549301576918591389863499496664857474425080684685856901827882395425129953869148927576615360,71879662700903482286525083506943815312950449537328846044050064976862419023558093933467932536612768547166939380590225500621,8774371986270019083649963028870694819562747786058704912089906509056406669553988653220600518938321202718486622306937323,8774372737987156817529004844888052249059817016540144806260981268105316375965686664671065984020681483184065744205883894,2652186115469355409108689594933887045748514953832947162599831918952839089509150388596635497021239082511016159935337531879053652227064122681855]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 373881972800023474957912250303166484863353407324376132333685672239900449421475348892547167431948544047457112735939262880007559178501407293779223451328330558060896546063868543021320612149531697555965637221119205672827627318365901717004038023059339887187503404338813074276332528864695718057155138401692798458268081713762037080529587157072604969844439876575446752742142541179283845052953873418864502697522229682607988118274443119110731740564967416355013294599293280707097449283971725587223996998649961050739001605534590775394311001106543681540977420809034589317916596119532843512778491028526717053190623144817222461196550449741420351832616181292275535863712038051226671911930005132609705949857948746717542631777708796186542002255706105262094759561668320871629926897389110313228748365977924949237156462677727469017978032232257381938760562847564395742739656698421808930439484951905631270107292909306344944409741521771116178477911629338996676935735901917051388837626648910418218990636511043966352248909157918253676199443616366356813154327792534596802126810349099411836060525131782824089994747943007861887184881767327882829948419922726152796379771422513275480290005603690869979345673024708121296450490485032602106128862593460000704390442736682659998263890642864065066368181509383213288160201639329023041795529637736907867508510103679044772469415859903074046273321583737294661862998746259937148362008630866234720502725023281102932473830734542861038934807721885104916948514400663157584823983083327716667498615859498162605714866960478498174548844118949467293185505633967032428107993963763227891321012622323758691942462034785735728412309435651332712291051381689937557280432632536496418850453995268904063681473890512870571371456883477723608403278680029337168489155290325994203815188867431438090332714185429963890640965087737945761982896265852356824810232183765931156494340292730468911038436740279677174947389000956120137925057843110010782095771432091789674854920371862291140987836724539607413751844163332864231354455723092923217144536923988274146149440108973831714094923019241390336455859323621403178945568588750288873129778005988816750204675617087822804258235540128032519011098501624021358345881861166314296808963423382037836995816900030968722994288507796364500009595042472224395860844692957552241237874694632732120660045037491000241733468663554293802985229781191617057277960528790052893394506278933223717774887948412734208661105909125703956525952606448577178942356766405303410152178126268650213250242436687281092613559746747418632512017641856954906095254742395463722109633258156572209484561518088634995380945277010562850095965943555915855276894627968089244627719080393975192908130892303517029327590770592529765901143932401456273553052646266721416251772889210873817555952059257414345472919046499118083042057999119874996993714918215809317940560760707540)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [130748331338362365277974478269380853482819344958189918164454804791434501921682390103602081525203354774967266133,5890266683862872185881388729135240425854346947868693788180468375210420547425277152270271493888112398933535574,6110442550997919050996027535084240772170817186828848776059276903791565143529771693844993274986684464842779479,6257226462421283627739120072383574336381797346135618767978482589512328207599434721561474462385732508782275417,6477402329556330492853758878332574682698267585095773755857291118093472803703929263136196243484304574691519322,6770970152403059646339943952931241811120227903709313739695702489534998931843255318569158618282400662570511195,6917754063826424223083036490230575375331208063016083731614908175255761995912918346285639805681448706510007132,40891843652658051479112226904386401,81921771140850322101763930304647825193056595218090013782032106188531784037784014514393190666407594788914779499362,4722653366777495269352516043917138963302,3005515444060717558503550274554435455527785,2532094848953307842953905340845839907910203625585992495233827822159001995308454640487712636924282220729852272752772361067,2592645885282676946920560690416701110155689775860976582268942042812468886507289038073114923891219342519268262779381984108,1037271317149845271319874070260474438441497357101651793876669454511026894996534569360728330357620591005565278333805,8247370153136321794693679296311414225939508244625777555085718704613139825676146976730155596774327498777835394973150065,51357209729990108810055933385806056272759257520571735032712100065365437721342264703321349260601339968550201428105237572187127579340165019038021371145078,2706085572309274689532806897112491807222651,69618121758313788727311059639415840409832227163293979665240115341199227003930616688467961375702531484269388728322930879359,310497842857179760615998224989336225045594076992975293720765591675064291482523611285902599716149407281624218712947651470324302756528106441,66682525770471857184026700489274768772289948947363891845098171049866823702676532646760737893425615006084451206603810646987,4717352494528613108947528609549644488073404485643466342349740975987040542817386737353873735166662659131382560624871072425914248146,124546711080725211910578818568484010394905433227478886005868364569732262464739127182580751357593574918523562965,2618409612661901696304860105469583725103213868207120446639350418614772351271101955390779915911941296632217693643036369696731215422870647843798,2532094848953307842953905340845839907910203625585992427801046643909135323580883103000353493217735829925183428026217638875,8581055893350610675618104204251044614860624272958333169173797539814797897348956226318978666814852948324515022345710557,70296009876373811531961691481370668690237663531602180559302729163876723468867488528060878352629034605821567618342122007520,20742921002625497849478392552209120525600388100800449968680980422659647813759061471325495270070299557369736710889334858951651,309095563882493288116244001941265392454082250998677665246527683837417974780262337767785904002714604488420655966039014,125354022593553717082665827523630344998065824103666120961423995841196459317122273835021397888288339160190790631,697741342592240186091691893776658541458117011074909006143455243245,5527938973809995756627547968111152167936486011447189171103945708000498410350290580569945700226087089230443737904842910705,70971833086654718289277906729701894232692746075178541664868936403236322867111061322238379634619653567684577539939465538546,1037271317134167058124629440786572342477518247154800275396026907766726971289788026262467203739954448552664028523507,66674807898900373314436398580007070007095615173689324189179756529007815315466743279221785826865918786871125636265323637748,169926008853508078382926991787697115345718379321757290667667491688418322554626032798307344160022447851612920709233424032799501301,20742921002625497849478392552209120525600388100800450520955504356496279182259765025118354414642784547318910441366587854400502,169926008853508078382926991787697115345718379321757290667667491685126509946429583001459621001633237772288673745728182189675359223,20742921002625497849478392552209120525600388100800449968546174105899864320323837659257465385506100505685158317218452964748280,169926008853508078382926991787697115345718379321757286143765875447076795524998238991121663957275091854977480367134620964404440057,169926008853508078382926991787697115345718379321757290667667356870582226885850721622009954971094850500301399881005411621622885370,169926008853508078382926991787697115345718379321757290667667356870582226885838746076924577857095404281791167102550228385998679035,169926008853508078382926991787697115345718379321757290667667599541370634553799118793883003997972969797163555923826444522439683068,20742921002625497849478392552209120525600388100800450520955517522139675796167092897225700142277957276299530866162071574260733,2532094848953307842953905340845839907910203625585992427801046643124488624999101958761221209436614169258458690095287479294,2532094848953307842953905340845839907910203625585992495233824206450220917894366418649090462860362758566582771358508362751]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 73947443294303791694729121756018066998080522499285351437073088384801268925640985370260071602816056837658354641176426629681851384440928235783141125390034223416507782245403316264936849030737215842275997510586861067116544794022317801459294822016736213384551192554224050684356610414380354778655139688015623540559088144398749766716647733817105480866385413831497433516531956263240486589843535394512130308839653645402323773949423880017882513162884148466083952192393611488734888780673261273304488603562463318434489314048450537354881580220024675588091022633230631192043106131408192943471041873933597134707706683433308130900051813902019930530265003351287539714396424901668342499261792183877220280267756356807511748937663180279876009555986589501416002886421939891793339776776837543137141864278580748555429633484866365537601522164100571334081148020751440455811696236468543705033513482874715895452609873267401277168537977074558222960981511027490225815096682806606916538591082979905975317520017781691038951784440950509036633481259654234247286024501856936930453828381839208617885684335153791354636970261444362050870161942585038769440245146823672033596953335527567876203735914038296164515729588754925400414238865273004379932032373735548720447564414870188740687313667116372964206099697275412057439904886993229326786666218122262964137718138873512757220741849361423613360349624223299398978141883207279047068035868417582216002167375053353433155910115375904755737589769177244198035897873792980081350621065467181246194574394002349773499350482011681544904009253277351166784233986068854180386405822719519269701251840724646087439696045696294634524688738596073016395079175664846742315768490504333585537133262777114538076152108788598876780410209432983673842346091019428386363174974473693463008317240101397182347144224610581843056015545019456909398497867344258654904677481889768883798043832276851573144115058649256694207196532964383185125007521425583178081147253511187974781557385857077383238857348831319533490810533007591444842088524131022413717482083007008298788926958488093701579007159083675250445953165121628065296432354993477576511560411005753905887438628407225141496219027990728349930817033283699195222827916172837278706999866620316523710950162721221442652706282144002313839971116855003010610359045400834611454349547358873638075495438527348364975754660468199576815306768410838372016043582653535303102887203303080718743151057727370144380727734120585136198434460345200586917138722092332828041093771375732532150165973837226291010144095989794376143314571476442947836023765199917316105972546729787542279982780043207028297188420317764942539588622930667574785484453072149775324446737089469894965378934189333005629747535834150416030045519354742889434446337537436215080802067216466110436527511873272524736856350452911132614506658972044390119282501733141634308969383807593692064515464221575951872473698028152636460541945337748019673834762045869993103460369442370132224566948492806847009250378136)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2532094848953307842953905340845839907910203625585992495233824206450220915701980130956961300419811608755525230035126561793,2532094848953307842953905340845839907910203625585992495233824206450220917894366418647096215139265149209554244229518175234,20742921002625497849478392552209120525600388100800450520955517521737916753197049905717779403445306288438515457270161323699203,8664785156664732855367561741206942331495752283119052402649957655241970984660180376349746182622188162454319949548727300,169926008853508078382926991787697115345718379321757286142882451914682179257653420445691916965476831380052724204978071953544948741,169926008853508078382926991787697115345718379321757286143765875447071371422454050489223207740087582959170388027564676730996239367,169926008853508078382926991787697115345718379321757286143434591622430647399762458747032389948855413618552271765337757001097260040,20742921002625497849478392552209120525600388100800450520955517521135437598219838365999291434232996219135278416478936190004233,1067908091873943697493681397787644741286099297147146981238298437594485817535341323860351788037940788390973568822282,298786750894780988009984323317946690468871777291,547204605563699885962787461979286540,8139963673200166565074532243700550870206884002623180314841034695500316442431797274158434030204744259058733450019318797,8414828679470998334626974951939023654546040683345582277623219383521961585917723783299583550807978917997531952226348047,5497676999183054976691712439401615785368803007257199735748353747632302444606185784393047580913129937799736006454322244625,5648980702977209776866863953386167262380309206055787050953275194304606016208735073140878363331888013860433457937100418067,5457333041481934318522175517108535642052576270023305512486437561030345797078645124348417211754491861185832351651395120149,5648984399621197065410700768155634179600484121834849445079338060148596987775207556762336202818252090862715790196247473175,8153984328218058826672090136,8469006437991056423124085579695577478356803195900932471655859823807801526578563708204332007931530533704350378745768987,2532094848953307842953905340845839907910203625585992454793904205724357012346180459575757095803591154733994627014368275484,8664785307026502119676650042412360227500572121741853092522468152007203414780826933973806073709760285126751964551556125,1057713031772384742291108444503455888023324186098910019619665031477583977168041754576909194772973781869375516683294,2532094848953307842953905340845839907910203625585992454793906817096764641439545079456255414777600772391524730178891787296,81921771140850322101763930304647825193056595218090013782032106188531784037784014514393190666407594788914779499555,70981927391724977256069409482190033583420623496611422976337227916178269382783884798167664928675918411492293375880702569508,8664785156279375808848760377372310634687071732522270880725501631808120306623543243735167940123341890444143138642701349,66682525770471857184026700489274768772289948947363891845098171049866823693176236742665637667459236554298636405716270820390,208410602610286890828381812515887181840166526165917891911646465657972550461205270094067539985406200122647461057081519961874623723521867623464,3066742608285120648497796797332905128838058692342674505522654145493302288801944537446437883398202161508517547240986311223416325254186,20742921002625497849478392552209120525600388100800449968600100582657901640265437542955990437810386473184673691304709446544427,309093609491370586298084148052470691883569778513915091284307451649064370242080249088254483696500004240328330785696812,4565178071326953654061600925257239773235947072047814965921808165719245694579936040017383840844203587069654610774436794244786138159,309093609491370586298084148052470691883569778513915099515847681451454675288288931586990038120454582457623626643516464,169926008853508078382926991787697115345718379321757290667667491688417318095730760689735494310022035453470612017561039805872188465,2532094848953307842953905340845839907910203625585992427830668538229721824607922638465956282372884511618044770821825735730,2532094848953307842953905340845839907910203625585992427830666529459074808518393992077114059099512687744123318822982757427,2532094848953307842953905340845839907910203625585992495237119233008155467756363835574938170149505586712421112536937638964,2532094848953307842953905340845839907910203625585992454793907821678253563199842366298011954730514917844212086046327942200,84326678745610727327122758435760106309089294148172133329636372143380766079501373560500018440753597940819480915002,570245937188548575606683107528833365406318106948957228175517649867509912014868156117769253889273316850851783032441885503368251,309093609491370586298084148052470691883569778513915099515847681451442982829175380393031945811078486740499149063564348,2532094848953307842953905340845839907910203625585992495233827822159001983616307737371292355326571974650626813436992007229,2532094848953307842953905340845839907910203625585992495233824206450220915701980130956961300409908088441242187835933568063,93417811297999827395388927293928919752115222120072986270177988625082156327918745756401989425714307907812162253728712046178471963541461118016,70981923697786877996092586716245895874357358319343561719556401308371008766686507659521637274276460956220343331710635715650,20742921002625497849478392552209120525600388100800450520955504355291051117156208123132376952174497263312431204390535176498243,20742921002625497849478392552209120525600388100800450520955487899240773726729154408417955595489161389900099623319318432951364,169926008853508078382926991787697115345718379321757290667667599533140500419299400737300329564259284262530198948944661514687720525,67572543208079025128809237836246280699305022745288054627961360330698901056720416809682010505687282656141700523255381732430,993532060070341427839344718754396885739201533402343454192976183807552928601127165850746680894948962781166856940626,70296009876373811531961691481370668690237663531602180559307665476436232268081626775525953337154608028764095875533687073876,4912437461100192498391180553304,66674807898900373314436398580007070007095615173689324148726668474379993831870796102929524242659098113980300263650022763610,4717485366536226931260048806833262738722217489620050437257469916896391936246910127106303276398984169257981040281533864777101716571,313496019312707584802014444710447238567941837438122837998295023013738998194251812650372892320836971810681654008785707813815883001766194269,69610099753409220483457033341142570024018353391050086605224955916851708550561050556077833858498812167680208412484745407582,69610099754611784423046281430528625547203384872858927234744373292025517306267805255741191771286153902084675883033918811231,69610099754611784423046281864429513706367793071814275292244361549228266725980687907386062093311990775181143939121426836581,38268560430854512201887812554370344660551947736792197989965632711783951576928131935776377831912997480787793571111901421336176355290221,69610099752506976437834337951307368661118835430381918063702144539822778906316328954518539238637894719237201934480448793713,8497326630348444629064162486581195587349290222300636430469907644391940932979171955034926479747003663618870246373436532,38268674830556247156067237884168009680618552676262666554267562693357222091557701194685514997277575484003842869918964328911088029641851,309093609491370586298084148057941368967581249000441712383105090620760685017477382778953316603327576469743611678927997,121244073073699508933859236479249005200158379643076561187686236641015093523171709058959924641114993929884904582,20743052159596410192817979526647057395336779004235818582115760457857155048554116303597824820095899094945298799771955065105544,8664553383749368038097729500424466086890444718338783298118596041029389443252832554421152361120790256872167039970684041,697741342592240186091870326960836140118326373891058787576960003210,85173332088910489638629665689543326805638632774821148779359371,4331965884616523138721537859161193294989,13364112482025311994312601554640963552707452430505182899342,20742921002625497849478392552209120525600388100800450520982480756802858673628923238494888238798224185809907756187120012733591,564792225430018652496394169511475526057431973977548023159881964447997492382464410644714811965877781027332550056894963428469912,169926008853508078382926991787697115345718379321757290667667599538078621102879044840650851906550555560571507815688170550220401817,24487546844556111999766572959256573417166908570,122858696099356519278033254389541674406479161395451031098797499183943487227938002363841217702504522413219359901,20742981551198450352738622429719795963996876138272232101247772794067614608949605801246323855488560445726466156221257325063329,8415777716574927919560485524401556166842442177516438441516672749330036494832304976345005259818874149234934768713444517,2356942552601718140629244280215431430147952817957179863784936909495142059449253652979543569710172118443171266472494638363462368079019,20742921002625497849478392552209120525600388100800450189671679710549217385391482966733439203552049989794157429970029735161005,2532094848953307842953905340845839907910203625585992481753852881645637827292257042956337695869806354621623106224139644078,21040728172612671531299070074938259338447749226727439473106751662733530749843764481575388881720862845175160027752588745161301984131641236116319414,421299992245125909206065072940873746989299391333438172770126277823,2559985635600968554813861482799288231172796278540801888055328197852165740930965260413630368901003031837758611450285409212122634482595833949380,20742921002625497849478392552209120525600388100800449968788836666182291036619880789896113906743637192830759891938922614336713,2568159390281793333170000192637397864122452836847082789661072656643358772766266333814148936955479967866637809867211638286292346393284801834186,20742921002625497849478392552209120525600388100800449968788836665378797482582168787394543599102330770645352833465562668575949,93546855011643839560087468471429487092376485866705,2967419107278430314271948193896984103464146,4671993065014146777899477258951615266326166418495690917903357050035382951259036118915323861032981932343518696454193298948413828428,38650142176830340242311115070010989598531533815129758708396034314375414479992631208916884244072580080723409952898311799581043052358994,20742921011247242267910651310437829997609185081823632228236489443212766160166627490633476941375178180914074371120396626931105,8497327532225483433092994429110675659010419851838367764509441555373335822821224509894499806092757816709841135192878527,730416145005480022420572817930474478614127147960511949,169926008853508078382926991787697115345718379321757290667667491678544290751803524436805679214677932423574196823759560625780534735,4671998766682402772406230976355654578263517778011189261062699139955624335981556132904064505297846675490379746266180041272979467769,173989520115594768786827126176920865261011622836792080695518699086655050413849682076993354010844536172700709077713065413911358975]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 9802408213576236988456164841852102768385488036355575500867015179956171972260080247358915174308916497204527085015529323723573057762948054718806820574326483620436452095992278823913269203939281226457286242655161992289524293789628108752374983760790828631009523068022210087393240785461366865152118642397674651532373464495974069676207722281011027203994208491724869279749544043340013050741201115750203297804094673922569650555252425634712268202991596344484315347265389547010186022789579585316787709953851736955534866615042600906353416251795373861316137170679008183576224225073719844626735788860558814418522614044697422330635211604589556457944352579336811118259896124078021061140126985337466373764380785779730715655706893539243255171038758860336000878890097074087384526679767710380183049816293669085117293893563681228385269317848895532885183592924927116779496527761588558628733886441173985055823293942694686484208448751489532850733644428550720346378036805009817205304941787278493504569764605694295282318508445242036617755850054154970431971229086839991083641562923286052360555434725915419818377058316810835997729443610592793691412231244498922913951854390224203378227524331751355845379121903246476385162243514562037209468890786282055731591238168347707199866986751635145725484040373473422376093766304655015866643664860509372938326699273794710171965231971353801546150251699998375056959053640990101627180562047869049569126387965333943461279843110384274128167730179991646750703068173268970391875645167346602799456576828469025035777063606098501038582104995265763645459257836440901219962822369790921505731122031091398135614011824831201112811335579193111492924455345290378408541949522616435682563754911901836030383636177975279074172951587558369711824976898165497377958340901818212902812113811779336436770556553136659310093102936297252037763896228810374128783235681340334095164046151173471305837727042647571138933196101616483893135297839218305534963319243290899372262106344784855032651401561278161599509259838906565586858309168966710465791944586953492863961433246827953048727352090723544934715626659032221070023427925186862816191322180876658939916900919811198180263020043228909101278335471642098101558315698839461088039590354679886395255660999736921508337806489381435921847990553440031726159498327817375674161594865719314189158956992966022284966535092909740841390850665839963459869377069537227312533488954341622452945282107945036414915651590670886739974175537627426575349766615063276539992981835006054862320986708140353969486038862919947104146496208098942682240193943734798088527803957759132637312298640076757970604972964969180468343916686635458940752903450144133669658768214602650745272534539843382838116845667826545323217721793342181178137142782032081812863079701011050498572900718367259866270656718394330697011935550250241670697123593230156183325456909632096467034060764023758066903600854056979915066566498418847882896775729652281964933863059759753381941171977644739777748437734980000181702623893229005798404243043389980788869913789592699607326725479180577902459579218799699700815346051130082456728335935879297102743156112946565179393922579601927569732590246834719030532989995163354068506687498482316924782467292518528617075272024051560646234909582111590737045705129153692203245710)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [172366333520316825252523870565809874456115009908938271418119434200811976788126382321973028305299414435974108393739367203868597441405740808578502078037,11530437208921860366061925037447935782859093925825506515497113487368702191633854667671367139090879187436888038197189048148437627282237662842102186736777014872,4763516015966881798448688094431313008887327592820948856818149358727933381601728155665895934567579964637125139153630481362735705735,38645640122664771020882319825578088355612405674967453182016812062206124929297904571696009071277015435883828230699849387499807230242447,8497327532225499111306189673740149561106383830948314616027922197920080122744931256437598067219375482852294036442689214,1006909358639745155349718865105181889351584533109365034588165596831058496719852911403629629706502301212768422964936,1047492174452153020083333424946228693280185215646061011542346901169475803490742978630955176732003268473780535668427,8497327532225452070651097046620540841416831990060790594846046506792476764156686188648556363444768666114828251718332121,570245937172537150978738896497110012961744124736627070940819386239243007661396230965817816908802072118667422146386578850819870,90988825716566302899356279462981420495062837604146,570245937172537150978738896497110012961744124736627070940873319300631186184068533634807653840634629946202589000587693439168460,2532094848953307842953905340845839907910203625585992427817502493000505157257615680732547164887237003497760935377987809229,313496019309999899553839734895333923106035586467677647345107447175125080275707777418242971752009278067053854242418407014208531522149003241,93547211823567016050057723370925050792959122976749,4718034869552422703786804339251376232382794997708884770010161143388120295567107792741613392574386391383444350973012652804643336175,172346259252743790471798692059152686553971962082949488029055379569464715385148328243657819963003738672682999875721818648951507136625757082959137058815]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 63104321575087409545971816576991698310019428512280674172798388292960223044478848381524666441494702638746942788536131906920016082561900176669524106207817461145943853642513757206509147344569563627326050554494245127725887299049424612899910573863820411040993988261579621824327051452800193673976729863403906246716822873583398907986807674648591804146359531879677753247171254900937245439468769518148236398727397920715110297122884943206329574375578637870190379598510662725948395077971971609064745387203757990960924017395910332636686204587780059960542431503408240993096573972578698168464975245825087974566986737259204763710111098151504659090538220992948443277558734994164644435535325729820314025270739556732758244111102927646273395002731993085904226869611765905813567064328428010963181856081998930064001339256918696330054790885316813626219215809270994235732036911603226216749659611126560680558378871277183815171471529699249330038119304728407670859084733014260380370103962808836742944969400180953173272024796921500843296995979846665142913493965941736976204321393406830746709141693457731224473602857667161933186873111736196828185643149395855439902726738038974902343691505062883504269383853218588775376585215535858538352612700140310499100594028938159115509689086291418908565188758367146495911748624642077365890428373994140042176644026200407463452387481038657595369947512070329805322689679145415356997214714406599265119425622258998458657742005932628262992598591634906689348591439500083679134283274839095080932885497272973270915113744532645055716059804544485157155410460255486156524008250361581627336297743487641768639990065231352564200657540027736813093723131846193979957454574387422351210923563778297537127816532801828073270929579052982460797347763002440948252058788142977798177311890488231705387119410377451685175035463670345362576295989992944181000489412320000721089121011725586543719226653032163297980588019674213271796052609497654985642955350211455855901892192520067639559770957283509161253371548156542860591924580775290477119226873112903661505194965632857121651643003612774788324867843634372764494711470774162087946264997668236472385054505165809344688060685015225959094190558201853848904913943177650616930969977985763250093582354797601318727379935627078727811572476797214544034695910419644146402874145226909897748566993201504455837034861070052134975145795734153634810247224947186170480695141494311662427340559381771949245890895263814521130947564330041164504567397341713446047014408676890507160280593933775818945066817094321881090113754220429057384482962515045225998450184001676654833258503342180976488894823288577445072946093827659992095227044745745114457691070798716941482711787355326459984607796189289433543575981280724167993658962848706752858965063064782762036130624170354265855258198467979394845337709365170924054937797594815743528532)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4671454717367886000183816774119942234595366259531895523442028530739471452911070560502322710790750637539076929042284183230397657113,8664785156279375808848760377372310634687071732522270880724295937864379633241305644429387003482464775478212501184819226,69610099755814238225426484043208039612759525430875276699785433065827650283692296276599871294339567789257677458986269519904,993532060070341427839344718754396885739201533402343454192976183807552928601127165850746680894948962781166856941602,581550966646878087674441419187050066580581844798956738265550513708577602483996930342688334549435400216810934912546762620252406,8497326629944699275751090532746575836585919300612353592163180258447721875618507171365347785121159026192906913291809135,8497326630201620396219931816131126002776176657314498229827551622042705843602949040113400546765487445057849554054001023,69610099752506976437834337951307374629119155851639046745712075109940330344368571714754079638867410581110433565889257386407,4671454717317424340817829040104325226182607869842448965147192412071878517232831393335468365211284246754155399244232231396369871359]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 31152559524915160670385072635301706705530271492796312691855113658030769042139478613942476073512267406168012931052385701512412963854167610772554119356225381524966739513891854282923768881194774362920231197560641313417231146491192201693381408549224475644026972274824609865594642675437509399427983460489025268949339817956573676328847109962733878985469677378743391236997082353735992911554062636071787876737624607876956254402099585010286235727151150331439928767062210816013214825951193580217562200158446709424695290148299146310411963527685083924321551601919295920693856950558204806800326139085357753625455002037783838784728376627197539041421428605880106012828506708467418027122853989109530761469032114472272951521287413419294317083533960981530285479769286904089026469725987302254496582653505037143675247103817132293128785111717346264042878724104003711101988997231272992302062826792488416380082151046742170995139171871874845451530600101955485883678201483150274631640182980920287925455277090619233970399019971323163861848945858859926871982481529642355219390246117708478080394875114886133778153588296191769540516829748775233569894778430112138262656193081568349609532255500682665592001841139190193000131114972949805308627229836457167064169665139290295527749138728629146490830557851805472817269669173598756323250040900000440564920688506879797479240272225300065093476175898897871340977907185195860537966129308781159133274216460075333262717404552154740730928889360490522448435450791994989648058112042441560949232709528651219503130755329865843252726228742779014021822689994427162899191996869712519018267501108042273209833462233749909733385864801139031067500985492150354734064395494758204012346430880533722157957859677612387137373057902642630101740734541093341193417722325175841606632064196515537037274561801757291129493649093832441595521867706772318418043215544796015406720470716150132328280193517481052128539147055466677943878384081747752855237550459511959959003337212938175173168443915978618395516631191796193028894447125154013107012809802121816566308185486422163448971840677133186453577431713684323959767312235723361924633939178031569067201509801268848619279905787376011013901938313450573866719088742956052088329234116886500971818276538656474156870362059380847389099192359267214950638411154374492838255879466965596453275836485964346082771567965009674882413117828398088273982621733865576223275230201135149032567881062223343173392420110271588335828817306903995875038511438606216803428795342457074137401662548074987036983416020927256680930317646288174616548910210158609228634526653091677070141601555974496999484281088370686039856854456009392730602012533563455080516001304449623821723750487090593914001472127196667478751776415000595902200737998195546449931734536599195107348200558206195336716916702179569603487492600454463250222167450342879742295826144)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [562238000368544064800669999481161888768055684547862422340235664802601630048165146463849501309635861263352]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 505 s17 12800 (Replay.Compact.unpack 505 12800 70256638196460186262134862753615333087044226146236643296636519802457831521630436230269403790524637300244591117159995359586919241052518501188559652359942695818110120131373198999281035960745025059989945172519102790838395504311088987936069167453116616560423121223137276430636185216658270115674504418128399034259034477911135015789620371692989671344776734740003363280236256765624273492879817789924262591100223609503093625859828150760544805363399507983778634994526825928419408606290817556735622006304193371736438662766976167393479198260135317087154246976928672500014175035013481460306933180458761860216233444799564352668821572154398288466199071233067253675824484686842334939035954518480450596921192331717417136816690042695681967854892658314777014116033995626855539800105571821115010477103001519276913528979090222122984011728429872118280242998933881488561989357467752660722747390932494058761945427085875468019034399892043622588997612701908549099262044829363478583835996930139867764868560805498536443041936308524021283108267901955352545795198008356781483517984596999758167392742327910516329162146283609168753590776412192775207271972830561691737647098866192220831513444749024798714678200144465316094210360846998061646157494561750495158280625830846667691356596321011880242753477078830661651868059295651841667051271635834450834916598577793242641208457076603922270626215085505398341191711060489393593577931884815617726275576100993005137274156268541049799934386080087524917260256688151764548684081196546112876608192497231140062729419685015703257662283298979947353018238715046539829507897431793098440942197899984102311135951635569983650424225267803332047038194902316473949956786740828300728723165115138315320159930733948192390471032380295375855837618910005585792921541508658215284249538401946914598649726450768702397260346310373670743139096585295021711886158245553946036299314482144827902317246600547320026341235152356479364006124670160712745971882663582200989137626220997690900851793300841367941017759152857513252011286253535992593243602423033942901542983354708307893694194736074882171213363281669271361948916910065895991031450748760574779158848219859439236003269488711514707989463455432179109714550106566727017313504600247035246518983117291516052134272364152154772420072112218754420781999612834657214798370548224350310428079597978845940774541695740432507987612053825719319481390948920669447865722216044132269530421043070362881812859696413423397394352274426996576041652828305657866255023291803260968181703361253672384050846177931015770759944348730689222015472512070918032548771589961825970283313520031418309006273972745285270572816447879258649413255554007139679859969012715807136713932796766864172068614169545317384701325284007111238443857851579003888780980296483989848223521894332769220025655709159154668604736141573522949840840498272180556713660526102577708)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345755866604571639425371044339653214272068702245510433015735517800 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13304
  rw [show get s18 13304 = 3618503004345755866604571639425371044339653214272068702245510433015735517800 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345755866604571639425371044339653214272068702245510433015735517800)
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
    (b72 : f 72 = false)
    (b73 : f 73 = false)
    (b77 : f 77 = true)
    (b78 : f 78 = true)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b90 : f 90 = true)
    (b94 : f 94 = false)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345755866604571639425371044339653214272068702245510433015735517800 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345755866604571639425371044339653214272068702245510433015735517800 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=138 ∨ z.val=144 ∨ z.val=146 ∨ z.val=155 ∨ z.val=157 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=188 ∨ z.val=205 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b20,b22,b26,b32,b49,b51,b61,b65,b69,b72,b73,b77,b78,b86,b87,b90,b94,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have b72 : plus l z d 72 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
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
