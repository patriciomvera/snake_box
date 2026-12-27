import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 466329117457)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 4407807) (leaf 70926889590849))) (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 70927023824959)))) (.fork (.fork (leaf 4506053) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (.fork (leaf 55597677) (leaf 4587997)) (.fork (leaf 97318524526761) (leaf 139104396091565))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 86322065858587) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 138005018271867)))) (.fork (.fork (leaf 121510599237829) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 141304358904001))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421576536091) (.fork (leaf 59930162339885) (leaf 56318661))) (.fork (leaf 689) (.fork (leaf 124806583574659) (leaf 475457037097)))) (.fork (.fork (leaf 4588029) (.fork (leaf 54225993848) (leaf 135804115935383))) (.fork (.fork (leaf 55794309) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 440421933773))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 1074605100974805312646807699506) (leaf 68725987057693))) (.fork (leaf 38118957065) (.fork (leaf 99509627953189) (leaf 4538825)))) (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95119231787051) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936))) (.fork (leaf 58384713) (.fork (leaf 139105066770555) (leaf 4391291)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 452503003883) (leaf 601))) (.fork (.fork (leaf 123709890928797) (leaf 52828443)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 35 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),⟨(incC true 14 28 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(monoC true 1 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555263) (.fork (leaf 85218258280467) (leaf 673))) (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 140204444672183)))) (.fork (.fork (leaf 96211495673899) (.fork (leaf 4538837) (leaf 69827243663423))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 35737953542185) (leaf 53598585))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 132503030833321))) (.fork (leaf 67626072629275) (.fork (leaf 99509627953203) (leaf 136903762026649)))) (.fork (.fork (leaf 107213323526147) (.fork (leaf 102815008776219) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 58384681)) (.fork (leaf 97318390046765) (leaf 51809779796))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(endC h 19 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203))) (.fork (leaf 42334217805837) (.fork (leaf 42145980485) (leaf 110511187370119)))) (.fork (.fork (leaf 435992208065) (.fork (leaf 822053845287203943693542834244) (leaf 57285435))) (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 56367819))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (leaf 1242968575382764907675556429942) (.fork (leaf 476933612333) (leaf 140204578889951)))) (.fork (.fork (leaf 96214717030447) (.fork (leaf 70927023808577) (leaf 106115288719541))) (.fork (.fork (leaf 43756789853) (leaf 67624059232283)) (.fork (leaf 53926305) (leaf 139104664330421))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571523) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))) (.fork (leaf 129207851573347) (.fork (leaf 450892194535) (leaf 4374827)))) (.fork (.fork (leaf 137996964618299) (.fork (leaf 4424185) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 49796268086) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (leaf 40132468775) (.fork (leaf 70926889525313) (leaf 15940131898786537499)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 871577491081897872010833952800) (leaf 44535523156041))) (.fork (.fork (leaf 4440533) (leaf 4587973)) (.fork (leaf 66527500754985) (leaf 55614063))))) :=
  ⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 31339772813353) (.fork (leaf 140202833862871) (leaf 53565813))) (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (leaf 16480603444543774819) (.fork (leaf 56548065) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 732911281978543932467369525284) (leaf 1252872095844639916863203786938))) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 51407077454) (leaf 453979579121)))) (.fork (.fork (leaf 623) (.fork (leaf 767577834835412069279418597398) (leaf 53205321))) (.fork (.fork (leaf 53330676293661) (leaf 141304224751841)) (.fork (leaf 62125695672361) (leaf 16516610251866202171))))) :=
  ⟨⟨⟨(monoC true 11 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 461496689413) (leaf 106115691372719))) (.fork (leaf 42686259806) (.fork (leaf 70927023349823) (leaf 444985893593)))) (.fork (.fork (leaf 1242966761957119472988094644342) (.fork (leaf 100617059377319) (leaf 58203051))) (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 647) (leaf 55528894341157))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 140203907735727))) (.fork (leaf 464852542219) (.fork (leaf 99515801968661) (leaf 48051224604)))) (.fork (.fork (leaf 127008828317795) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 22 44 9 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 50601672770) (leaf 99516339658901))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 139103322218653)))) (.fork (.fork (leaf 53008689) (.fork (leaf 57105189) (leaf 141304358969569))) (.fork (leaf 35737416622125) (.fork (leaf 85218258542619) (leaf 68727060930605))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 2 1 (by decide)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (leaf 45636067449) (.fork (leaf 69823216672815) (leaf 443643552467)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 96214716899371))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 69827109511271))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 136904298930329))) (.fork (leaf 4432411) (.fork (leaf 4374813) (leaf 16228415060087103611)))) (.fork (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (leaf 137997098901619) (.fork (leaf 70927023825015) (leaf 52212482138))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 95117218521101) (leaf 631))) (.fork (leaf 4489693) (.fork (leaf 437334549187) (leaf 68727597867061)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4407711) (leaf 141303956250817))) (.fork (.fork (leaf 123709622509721) (leaf 128107132035209)) (.fork (leaf 16516663028424859803) (leaf 4538777))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 1188499817268455153417153937504) (leaf 931005867408065628105368862776))) (.fork (leaf 4473335) (.fork (leaf 58399683) (leaf 140204578824383)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 85214097530891) (leaf 132506789388457))) (.fork (leaf 136901614297269) (.fork (leaf 67623924883483) (leaf 53959077))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 473577759523) (leaf 583))) (.fork (leaf 101716972740661) (.fork (leaf 83022322917507) (leaf 56908557)))) (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 133605897822307))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 4424105))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384761) (.fork (leaf 4555177) (leaf 140204713140347))) (.fork (leaf 4555201) (.fork (leaf 55530505150469) (leaf 101716973494325)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 105015105871919) (leaf 4432411))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 136905372803273))))) :=
  ⟨⟨⟨(endC h 59 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 458812007165) (.fork (leaf 101716973658265) (leaf 665))) (.fork (leaf 35738356211759) (.fork (leaf 4440461) (leaf 473846227747)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 35737953558581) (leaf 123710025162959)) (.fork (leaf 437603017411) (leaf 68727329169461))))) :=
  ⟨⟨⟨(incC true 18 37 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 4538783) (leaf 57449295))) (.fork (leaf 106114751783085) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 16516663028425121947) (leaf 86322065793051))) (.fork (leaf 56531679) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54532587) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (leaf 55401045) (.fork (leaf 615) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 35737416605737) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240)) (.fork (leaf 139100905971885) (leaf 124801482793059))))) :=
  ⟨⟨⟨(monoC true 10 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 4 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5014110) (.fork (leaf 96217938911367) (leaf 54303183))) (.fork (leaf 53331750395977) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 29140078370853) (leaf 66528440279095))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (leaf 40134925950981) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (leaf 99509627953173) (.fork (leaf 4587977) (leaf 464718308107))) (.fork (.fork (leaf 46732801122309) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 137997233119347))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (leaf 70926889607285) (.fork (leaf 134705812644067) (leaf 98416693764227)))) (.fork (.fork (leaf 55253571) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))) (.fork (leaf 123710025179351) (.fork (leaf 67627146567723) (leaf 56171187))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 14 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 58006419))) (.fork (leaf 107211175518211) (.fork (leaf 4440573) (leaf 69827243532351)))) (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 140202833862815))) (.fork (.fork (leaf 4530727) (leaf 40134925950983)) (.fork (leaf 53332555767885) (leaf 136904298930377))))) :=
  ⟨⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 448073278175)))) (.fork (.fork (leaf 58384685) (.fork (leaf 72022507970563) (leaf 4522491))) (.fork (.fork (leaf 51944013910) (leaf 87421443301511)) (.fork (leaf 454248047345) (leaf 629))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 21 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 16228362279233740827) (leaf 66527500640329))) (.fork (leaf 4473241) (.fork (leaf 461765157637) (leaf 140200686117039)))) (.fork (.fork (leaf 124802288115811) (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 58383297)) (.fork (leaf 70927023743073) (leaf 136905372803301))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653))) (.fork (leaf 67624193450011) (.fork (leaf 53942691) (leaf 56628003282983)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 99513654485013) (leaf 4596271))) (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701))))) :=
  ⟨⟨⟨(monoC true 18 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743)))) (.fork (.fork (leaf 841863303177095435342177665044) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (.fork (leaf 4596271) (leaf 4555235)) (.fork (leaf 452368769771) (leaf 599))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 96218475782191) (leaf 4489727))) (.fork (leaf 70926889394241) (.fork (leaf 67627280851043) (leaf 15935627749403353115)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (leaf 69823350956087) (.fork (leaf 4505997) (leaf 54122937))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 473980461859) (leaf 4473301))) (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 106114751766697))) (.fork (.fork (leaf 89620063739907) (leaf 4227357)) (.fork (leaf 16476099295160590435) (leaf 87421577486363))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 6 (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 463241732871) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061)))) (.fork (.fork (leaf 58384669) (.fork (leaf 72018749874179) (leaf 4407803))) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 56630151028807) (leaf 4506085))))) :=
  ⟨⟨⟨(incC true 21 42 8 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩,⟨⟨(endC h 13 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55433817) (.fork (leaf 41877512257) (leaf 57269049))) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 141304224751809) (leaf 16512106102483017787)))) (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4506089) (leaf 56351433))) (.fork (.fork (leaf 124801348558915) (leaf 54335955)) (.fork (leaf 62128917192781) (leaf 96218610196615))))) :=
  ⟨⟨⟨(monoC true 15 6 (by decide)),⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 70927023808625) (leaf 55827081))) (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 440690401997)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232)) (.fork (leaf 127008828055651) (leaf 55024167))))) :=
  ⟨⟨⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119291) (.fork (leaf 1247920940039705221737177612408) (leaf 140204578398331))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 61029808365607) (leaf 117110136316053)))) (.fork (.fork (leaf 452771472107) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 141304358969537) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 57730333745161))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 681))) (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 55777923)))) (.fork (.fork (leaf 43085619283) (.fork (leaf 66524279119913) (leaf 53746059))) (.fork (leaf 69827109511255) (.fork (leaf 68725987057741) (leaf 99513654485043))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 10 (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 16223910910703919227))) (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 4440517) (leaf 66528037642343))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 4522461) (leaf 1228113899115955196763739390064))) (.fork (leaf 16512158879041675419) (.fork (leaf 4571545) (leaf 56498907)))) (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 70922862583841))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)) (.fork (leaf 931005867666333557036501631032) (leaf 4522487))))) :=
  ⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 70926889590897))) (.fork (leaf 85216110813211) (.fork (leaf 16084264681195659291) (leaf 136904835899593)))) (.fork (.fork (leaf 55990941) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 57826173) (leaf 134702322065461))))) :=
  ⟨⟨⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 466194883345) (leaf 4456897))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (leaf 4571551) (.fork (leaf 470624609051) (leaf 89619526868995))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel)),⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512158879041937563) (.fork (leaf 139104127590573) (leaf 102814874558491))) (.fork (leaf 463107498759) (.fork (leaf 792339658304644129070137147424) (leaf 132506252353743)))) (.fork (.fork (leaf 138004481400955) (.fork (leaf 886434585716887172541300916262) (leaf 51272843340))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 53188935) (leaf 87421577519247))) (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 16512123694669062235)))) (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 5014111))) (.fork (.fork (leaf 54319569) (leaf 62127843418185)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 25 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476665144109) (.fork (leaf 96210421866511) (leaf 54628696190))) (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 43354087511)))) (.fork (.fork (leaf 440556167885) (.fork (leaf 139104933028021) (leaf 472235418401))) (.fork (.fork (leaf 4440499) (leaf 51132995575837)) (.fork (leaf 99513654517813) (leaf 4505987))))) :=
  ⟨⟨⟨(incC true 30 61 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 58384719) (leaf 140204578791547)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 128108474425541))) (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4972590) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581))) (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801)))) (.fork (.fork (leaf 136905775325399) (.fork (leaf 70926084087873) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 679)) (.fork (leaf 54155709) (leaf 4465183))))) :=
  ⟨⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))) (.fork (leaf 42951385169) (.fork (leaf 66524816023605) (leaf 132504104607917)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 4407683) (leaf 16476112489837125755))) (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 127008962797667))))) :=
  ⟨⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 4555259))) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 135805324288227)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 42280214599) (leaf 4440541))) (.fork (.fork (leaf 53385567) (leaf 1025081454921766890906921844766)) (.fork (leaf 16223858129850556443) (leaf 4522393))))) :=
  ⟨⟨⟨(monoC true 11 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 4456951) (leaf 478275953455)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 85214097530899) (leaf 55974555))) (.fork (leaf 101717107974297) (.fork (leaf 57809787) (leaf 39058595863))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 466060649233) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 137996964552763)))) (.fork (.fork (leaf 4473337) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 50064736314))))) :=
  ⟨⟨⟨(incC true 23 47 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (leaf 40266702889) (.fork (leaf 139103322218709) (leaf 52642485)))) (.fork (.fork (leaf 57072417) (.fork (leaf 66526963769429) (leaf 85216110796819))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 443375084243))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57990033) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 4489713) (leaf 67626072694811))) (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 87421577420827) (leaf 127008827564131))))) :=
  ⟨⟨⟨(monoC true 29 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538849) (.fork (leaf 72019286745091) (leaf 4440571))) (.fork (leaf 121510330671253) (.fork (leaf 454113813233) (leaf 625)))) (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 92919001325703) (leaf 822053844696854088489839919116))) (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 4424089))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel)),⟨(incC true 15 31 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461630923525) (.fork (leaf 445120127705) (leaf 1242968575382764907675556167798))) (.fork (leaf 58219437) (.fork (leaf 140204578889967) (leaf 70927023808609)))) (.fork (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 30239724216359))) (.fork (.fork (leaf 139104664461493) (leaf 99509359386645)) (.fork (leaf 4563499) (leaf 56875785))))) :=
  ⟨⟨⟨(incC true 20 41 7 (by decide +kernel)),⟨(incC true 9 19 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 17 35 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 133606435217507) (leaf 55040553))) (.fork (leaf 137996964618331) (.fork (leaf 1247920940039705221737177874552) (leaf 58384737)))) (.fork (.fork (leaf 72018481422339) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (.fork (leaf 65427854876743) (leaf 4440501)) (.fork (leaf 141304358904033) (leaf 62125695688749))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473303) (.fork (leaf 86322064891931) (leaf 1208304440598833875863278780520))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 106115557138605) (leaf 46173003905)))) (.fork (.fork (leaf 443777786579) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 643) (leaf 53762445)) (.fork (leaf 138005287166179) (leaf 57629541))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 99509896421429) (leaf 464584073995))) (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 125909316690019)))) (.fork (.fork (leaf 54843921) (.fork (leaf 737863646672391243276268879882) (leaf 132506252353737))) (.fork (leaf 137997098901595) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023824991) (.fork (leaf 62129454243913) (leaf 633))) (.fork (leaf 4538845) (.fork (leaf 110512261243017) (leaf 437468783299)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (.fork (leaf 4571567) (leaf 99517815234611)) (.fork (leaf 51129505521691) (leaf 62129856897071))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (leaf 1105924) (.fork (leaf 54499815) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 7129) (.fork (leaf 1262776220732490710621275799678) (leaf 70926889590881))) (.fork (.fork (leaf 85218258296859) (leaf 16079760531812474907)) (.fork (leaf 458677773053) (leaf 106115288703129))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(limitC h true),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,⟨(incC true 18 37 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 657) (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796))) (.fork (leaf 53975463) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 7 5 (by decide)),⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 466329117457)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 4407807) (leaf 70926889590849))) (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 70927023824959)))) (.fork (.fork (leaf 4506053) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (.fork (leaf 55597677) (leaf 4587997)) (.fork (leaf 97318524526761) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 138005018271867)))) (.fork (.fork (leaf 121510599237829) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 87421576536091) (.fork (leaf 59930162339885) (leaf 56318661))) (.fork (leaf 689) (.fork (leaf 124806583574659) (leaf 475457037097)))) (.fork (.fork (leaf 4588029) (.fork (leaf 54225993848) (leaf 135804115935383))) (.fork (.fork (leaf 55794309) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 440421933773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 1074605100974805312646807699506) (leaf 68725987057693))) (.fork (leaf 38118957065) (.fork (leaf 99509627953189) (leaf 4538825)))) (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))) (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))))) (.fork (.fork (.fork (leaf 95119231787051) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936))) (.fork (leaf 58384713) (.fork (leaf 139105066770555) (leaf 4391291)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 452503003883) (leaf 601))) (.fork (.fork (leaf 123709890928797) (leaf 52828443)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)))))) (.fork (.fork (.fork (.fork (leaf 4555263) (.fork (leaf 85218258280467) (leaf 673))) (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 140204444672183)))) (.fork (.fork (leaf 96211495673899) (.fork (leaf 4538837) (leaf 69827243663423))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 35737953542185) (leaf 53598585))))) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 132503030833321))) (.fork (leaf 67626072629275) (.fork (leaf 99509627953203) (leaf 136903762026649)))) (.fork (.fork (leaf 107213323526147) (.fork (leaf 102815008776219) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 58384681)) (.fork (leaf 97318390046765) (leaf 51809779796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203))) (.fork (leaf 42334217805837) (.fork (leaf 42145980485) (leaf 110511187370119)))) (.fork (.fork (leaf 435992208065) (.fork (leaf 822053845287203943693542834244) (leaf 57285435))) (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 56367819))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (leaf 1242968575382764907675556429942) (.fork (leaf 476933612333) (leaf 140204578889951)))) (.fork (.fork (leaf 96214717030447) (.fork (leaf 70927023808577) (leaf 106115288719541))) (.fork (.fork (leaf 43756789853) (leaf 67624059232283)) (.fork (leaf 53926305) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 4571523) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))) (.fork (leaf 129207851573347) (.fork (leaf 450892194535) (leaf 4374827)))) (.fork (.fork (leaf 137996964618299) (.fork (leaf 4424185) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585))))) (.fork (.fork (.fork (leaf 49796268086) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (leaf 40132468775) (.fork (leaf 70926889525313) (leaf 15940131898786537499)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 871577491081897872010833952800) (leaf 44535523156041))) (.fork (.fork (leaf 4440533) (leaf 4587973)) (.fork (leaf 66527500754985) (leaf 55614063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31339772813353) (.fork (leaf 140202833862871) (leaf 53565813))) (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (leaf 16480603444543774819) (.fork (leaf 56548065) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 732911281978543932467369525284) (leaf 1252872095844639916863203786938))) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 51407077454) (leaf 453979579121)))) (.fork (.fork (leaf 623) (.fork (leaf 767577834835412069279418597398) (leaf 53205321))) (.fork (.fork (leaf 53330676293661) (leaf 141304224751841)) (.fork (leaf 62125695672361) (leaf 16516610251866202171)))))) (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 461496689413) (leaf 106115691372719))) (.fork (leaf 42686259806) (.fork (leaf 70927023349823) (leaf 444985893593)))) (.fork (.fork (leaf 1242966761957119472988094644342) (.fork (leaf 100617059377319) (leaf 58203051))) (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 647) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 140203907735727))) (.fork (leaf 464852542219) (.fork (leaf 99515801968661) (leaf 48051224604)))) (.fork (.fork (leaf 127008828317795) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 50601672770) (leaf 99516339658901))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 139103322218653)))) (.fork (.fork (leaf 53008689) (.fork (leaf 57105189) (leaf 141304358969569))) (.fork (leaf 35737416622125) (.fork (leaf 85218258542619) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (leaf 45636067449) (.fork (leaf 69823216672815) (leaf 443643552467)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 96214716899371))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 136904298930329))) (.fork (leaf 4432411) (.fork (leaf 4374813) (leaf 16228415060087103611)))) (.fork (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (leaf 137997098901619) (.fork (leaf 70927023825015) (leaf 52212482138))))) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 95117218521101) (leaf 631))) (.fork (leaf 4489693) (.fork (leaf 437334549187) (leaf 68727597867061)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4407711) (leaf 141303956250817))) (.fork (.fork (leaf 123709622509721) (leaf 128107132035209)) (.fork (leaf 16516663028424859803) (leaf 4538777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 1188499817268455153417153937504) (leaf 931005867408065628105368862776))) (.fork (leaf 4473335) (.fork (leaf 58399683) (leaf 140204578824383)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 85214097530891) (leaf 132506789388457))) (.fork (leaf 136901614297269) (.fork (leaf 67623924883483) (leaf 53959077))))) (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 473577759523) (leaf 583))) (.fork (leaf 101716972740661) (.fork (leaf 83022322917507) (leaf 56908557)))) (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 133605897822307))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 58384761) (.fork (leaf 4555177) (leaf 140204713140347))) (.fork (leaf 4555201) (.fork (leaf 55530505150469) (leaf 101716973494325)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 105015105871919) (leaf 4432411))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 458812007165) (.fork (leaf 101716973658265) (leaf 665))) (.fork (leaf 35738356211759) (.fork (leaf 4440461) (leaf 473846227747)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 35737953558581) (leaf 123710025162959)) (.fork (leaf 437603017411) (leaf 68727329169461)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 4538783) (leaf 57449295))) (.fork (leaf 106114751783085) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 16516663028425121947) (leaf 86322065793051))) (.fork (leaf 56531679) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))))) (.fork (.fork (.fork (leaf 54532587) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (leaf 55401045) (.fork (leaf 615) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 35737416605737) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240)) (.fork (leaf 139100905971885) (leaf 124801482793059)))))) (.fork (.fork (.fork (.fork (leaf 5014110) (.fork (leaf 96217938911367) (leaf 54303183))) (.fork (leaf 53331750395977) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 29140078370853) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (leaf 40134925950981) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (leaf 99509627953173) (.fork (leaf 4587977) (leaf 464718308107))) (.fork (.fork (leaf 46732801122309) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 137997233119347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (leaf 70926889607285) (.fork (leaf 134705812644067) (leaf 98416693764227)))) (.fork (.fork (leaf 55253571) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))) (.fork (leaf 123710025179351) (.fork (leaf 67627146567723) (leaf 56171187))))) (.fork (.fork (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 58006419))) (.fork (leaf 107211175518211) (.fork (leaf 4440573) (leaf 69827243532351)))) (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 140202833862815))) (.fork (.fork (leaf 4530727) (leaf 40134925950983)) (.fork (leaf 53332555767885) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 448073278175)))) (.fork (.fork (leaf 58384685) (.fork (leaf 72022507970563) (leaf 4522491))) (.fork (.fork (leaf 51944013910) (leaf 87421443301511)) (.fork (leaf 454248047345) (leaf 629))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 16228362279233740827) (leaf 66527500640329))) (.fork (leaf 4473241) (.fork (leaf 461765157637) (leaf 140200686117039)))) (.fork (.fork (leaf 124802288115811) (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 58383297)) (.fork (leaf 70927023743073) (leaf 136905372803301)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653))) (.fork (leaf 67624193450011) (.fork (leaf 53942691) (leaf 56628003282983)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 99513654485013) (leaf 4596271))) (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743)))) (.fork (.fork (leaf 841863303177095435342177665044) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (.fork (leaf 4596271) (leaf 4555235)) (.fork (leaf 452368769771) (leaf 599)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 96218475782191) (leaf 4489727))) (.fork (leaf 70926889394241) (.fork (leaf 67627280851043) (leaf 15935627749403353115)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (leaf 69823350956087) (.fork (leaf 4505997) (leaf 54122937))))) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 473980461859) (leaf 4473301))) (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 106114751766697))) (.fork (.fork (leaf 89620063739907) (leaf 4227357)) (.fork (leaf 16476099295160590435) (leaf 87421577486363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 463241732871) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061)))) (.fork (.fork (leaf 58384669) (.fork (leaf 72018749874179) (leaf 4407803))) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 56630151028807) (leaf 4506085))))) (.fork (.fork (.fork (leaf 55433817) (.fork (leaf 41877512257) (leaf 57269049))) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 141304224751809) (leaf 16512106102483017787)))) (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4506089) (leaf 56351433))) (.fork (.fork (leaf 124801348558915) (leaf 54335955)) (.fork (leaf 62128917192781) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 70927023808625) (leaf 55827081))) (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 440690401997)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232)) (.fork (leaf 127008828055651) (leaf 55024167))))) (.fork (.fork (.fork (leaf 137997233119291) (.fork (leaf 1247920940039705221737177612408) (leaf 140204578398331))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 61029808365607) (leaf 117110136316053)))) (.fork (.fork (leaf 452771472107) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 141304358969537) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 57730333745161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 681))) (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 55777923)))) (.fork (.fork (leaf 43085619283) (.fork (leaf 66524279119913) (leaf 53746059))) (.fork (leaf 69827109511255) (.fork (leaf 68725987057741) (leaf 99513654485043))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 16223910910703919227))) (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 4440517) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 4522461) (leaf 1228113899115955196763739390064))) (.fork (leaf 16512158879041675419) (.fork (leaf 4571545) (leaf 56498907)))) (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 70922862583841))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)) (.fork (leaf 931005867666333557036501631032) (leaf 4522487))))) (.fork (.fork (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 70926889590897))) (.fork (leaf 85216110813211) (.fork (leaf 16084264681195659291) (leaf 136904835899593)))) (.fork (.fork (leaf 55990941) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 57826173) (leaf 134702322065461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 466194883345) (leaf 4456897))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 451160662759) (leaf 139105066262651)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (leaf 4571551) (.fork (leaf 470624609051) (leaf 89619526868995))))) (.fork (.fork (.fork (leaf 16512158879041937563) (.fork (leaf 139104127590573) (leaf 102814874558491))) (.fork (leaf 463107498759) (.fork (leaf 792339658304644129070137147424) (leaf 132506252353743)))) (.fork (.fork (leaf 138004481400955) (.fork (leaf 886434585716887172541300916262) (leaf 51272843340))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)))))) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 53188935) (leaf 87421577519247))) (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 16512123694669062235)))) (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 5014111))) (.fork (.fork (leaf 54319569) (leaf 62127843418185)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 476665144109) (.fork (leaf 96210421866511) (leaf 54628696190))) (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 43354087511)))) (.fork (.fork (leaf 440556167885) (.fork (leaf 139104933028021) (leaf 472235418401))) (.fork (.fork (leaf 4440499) (leaf 51132995575837)) (.fork (leaf 99513654517813) (leaf 4505987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 58384719) (leaf 140204578791547)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 128108474425541))) (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))))) (.fork (.fork (.fork (leaf 4972590) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581))) (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801)))) (.fork (.fork (leaf 136905775325399) (.fork (leaf 70926084087873) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 679)) (.fork (leaf 54155709) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))) (.fork (leaf 42951385169) (.fork (leaf 66524816023605) (leaf 132504104607917)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 4407683) (leaf 16476112489837125755))) (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 4555259))) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 135805324288227)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 42280214599) (leaf 4440541))) (.fork (.fork (leaf 53385567) (leaf 1025081454921766890906921844766)) (.fork (leaf 16223858129850556443) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 4456951) (leaf 478275953455)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 85214097530899) (leaf 55974555))) (.fork (leaf 101717107974297) (.fork (leaf 57809787) (leaf 39058595863))))) (.fork (.fork (.fork (leaf 466060649233) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 137996964552763)))) (.fork (.fork (leaf 4473337) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 50064736314)))))) (.fork (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (leaf 40266702889) (.fork (leaf 139103322218709) (leaf 52642485)))) (.fork (.fork (leaf 57072417) (.fork (leaf 66526963769429) (leaf 85216110796819))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 443375084243))))) (.fork (.fork (.fork (leaf 57990033) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 4489713) (leaf 67626072694811))) (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 87421577420827) (leaf 127008827564131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538849) (.fork (leaf 72019286745091) (leaf 4440571))) (.fork (leaf 121510330671253) (.fork (leaf 454113813233) (leaf 625)))) (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 92919001325703) (leaf 822053844696854088489839919116))) (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 4424089))))) (.fork (.fork (.fork (leaf 461630923525) (.fork (leaf 445120127705) (leaf 1242968575382764907675556167798))) (.fork (leaf 58219437) (.fork (leaf 140204578889967) (leaf 70927023808609)))) (.fork (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 30239724216359))) (.fork (.fork (leaf 139104664461493) (leaf 99509359386645)) (.fork (leaf 4563499) (leaf 56875785)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 133606435217507) (leaf 55040553))) (.fork (leaf 137996964618331) (.fork (leaf 1247920940039705221737177874552) (leaf 58384737)))) (.fork (.fork (leaf 72018481422339) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (.fork (leaf 65427854876743) (leaf 4440501)) (.fork (leaf 141304358904033) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 4473303) (.fork (leaf 86322064891931) (leaf 1208304440598833875863278780520))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 106115557138605) (leaf 46173003905)))) (.fork (.fork (leaf 443777786579) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 643) (leaf 53762445)) (.fork (leaf 138005287166179) (leaf 57629541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 99509896421429) (leaf 464584073995))) (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 125909316690019)))) (.fork (.fork (leaf 54843921) (.fork (leaf 737863646672391243276268879882) (leaf 132506252353737))) (.fork (leaf 137997098901595) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876))))) (.fork (.fork (.fork (leaf 70927023824991) (.fork (leaf 62129454243913) (leaf 633))) (.fork (leaf 4538845) (.fork (leaf 110512261243017) (leaf 437468783299)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (.fork (leaf 4571567) (leaf 99517815234611)) (.fork (leaf 51129505521691) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (leaf 1105924) (.fork (leaf 54499815) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 7129) (.fork (leaf 1262776220732490710621275799678) (leaf 70926889590881))) (.fork (.fork (leaf 85218258296859) (leaf 16079760531812474907)) (.fork (leaf 458677773053) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 657) (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796))) (.fork (leaf 53975463) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,8151543455078254375821217840,61012657446417443157702017767968817,15575365796859955,105665814684427440984132,127596536662731886675,955101107435453978611801,7965368878857601491774836834,534321373445732412519602469124280424,127596536630518583407,116292382422731106390128,8451416384296620163979120755,8448998237509485726276882550,2520761214370643857659362973193361171407852240965771,8451416384296690532723298445,559878120757257931113495510918467757,212692057335377215059296949878408515766,126803903128046244032,147384471745,127596536630519107784,8212023098997335974059544778,8151540208451297402940133579,3822993396831870252159535780044,3922040688347417082706274947277,4476666847251496850742610890958,4476647504438383016675815592143,36775956688,40534511825,44830003410,45366939859,49125494996,51273240789,51810177238,52884050135,53420986584,53957923033,55568732378,56105668827,56642605276,57179541725,57716478174,58253414623,59327287520,60401160417,62548906210,64696652003,66307461348,66844397797,68992143590,170744811751,968393193505261845844200,1895449268457,1901354979562,1907260625131,8451390126077147916300030207,127989809984170758401,70363060031578063471875343061259,15624128417435931,15575371702440220,1038482444534174224814367,8507328170868614942659023162,8451416384314775299976958277,303476245283290184458277228,955101557795416715661677,535943966214024545126697534186688884,1761687081336,170726461818,148996395387,147384996220,955102134256169019085181,162678575486,54766539135,281811021314179117142555161706762604928,129132171650,133426352515,121467850038112489860,8151566181466953185988809094,118260847290719539592,121467608145554379150,117432083801528930707,281815159004974887521045105129060307366,4377205961645318375268730725005292310952,121503834853592469932,298430265989197074789641270440882180530,252573684006177816238196290913606439347,534321373445732411943141716820857269,546983182628707556273842508087267774,8153984033592630577723019713,4482700129461215894136961126892461298115,7965368878857601483184902600,567244319581955947308330195986780639,1328295857823684442313674362429589875620587985176703645212578289,148461097458,146850484723,125910946292,150606221813,1840079802870,959924146214113622600290808,543083374394509933115926966639366652,544868226439631280113234324752536061,569112745679733948573217150903357951]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 550351010058154557340173883217076843765451513182642530254659966591809062600915010876599820027442516978601424361941995068425728023793700907870997503642524945910670621418650164395251842898862911346951938681535343234239356535678405099308075677276156525376058887237972934077722954934578137204249736048766307775453988920063630812422289674926799919511265371595364149296152173829962536591933272225327981101642485044159035175499655369955580974557294563469192875177840866764634581732599192653842461453549524592672373199791215996387997658924880116955482745571033357322842723880224370283433297481230946344304583166928249617407534429533262290884829589977934167699569145231142954896149321154243171476614176544676203862904960905432120224533737016890697604645196288467487490463609413448393373666626831321628475770614536255862058779210952606478636618958678766448955618352641993226556113363934766583978118112389080399435866211779030651148041985814640349230865672038424636097654845761058457731380375723934271885848159744221465927946264313199827690707322275160796307877830621132018246721840542735656707348041320586230943899811391487770219663340100826077089794391366269702200270482873273321875028010118783487842476888660025343908309465724316064871759129141898901938970848478755581243751891881040674927704101053889221211485946208968518194206000762132187063638506956498510608258564346280179531206247515973245834194709195773771408513759748625199295616070046538463537578787541750384040948243878397086065297071654019698846043940079238102940681957992752183180107601342685083489503246408876073899657818360442437726766447096705576156758601918384610910219728897673334658903479662310646994353010549242622124347268532211965131578126524103161922461400970382042116263747665543684157453479043268160816192717904915552037747719620917982739619787239340041226710302253035480980396144486003284213948360063229786849398200573437553089787166383076561440225817395633196060020225091954191965317620452484217526273108537572347742091190965203047421473356734501967946429675927223976234055552759932878681794486182678367730901191803664725454222377444614602247281673448879750401380393050544435165477715758974088581080143258790376011090037406623889148122249796425647507334960432305493573135594397263290164124527443768654316048556585654867561548763641572106338044612529168534653206259955668260494323364114864274085487561223516006927727241876657616790323892657077732741279926381749060587666636485677073180186095819586788463114563012277902062185689043341973834037274531198637009231308724477882746762170562184263070005535451011690988157456772599569829692965446889395789256811554079083017427193768392935892263944497337176736439102230536588515912896090531220440545847173626925533278634590503455176934584628072359172025646322457791321280137542516437673075820167649763609585630499942663796065692043310143926887630025321153433438500369414369771373857585956634579676017282096495178189984077797418245395532693032611972372576099050620491852308313853824990240183517045668218209457382884360150293958265569221957732264898130411828544538514131814452667001512609841053281277311789410481189103999174411998686236727120590138957690311754202735168140450285295245773106466209999227942)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [15324652449206788,1797660381704,15320253865824778,145237709333,1798735696413,311057201673539447808240220712296157727,150605697568,567164715057864448183450861143331365,1846523040294,121503641340619854377,1834710438442,15223485031092789,25151980588367353846827924534792758,1786386158137,1792291738170,8451718616184010128357429820,281811021314183953288591506789509632573,337644682622688423273093138116352283198,121467801659600867903,15421421283807815,123125328636371276365,15131114779873870,126764729727234609745,38682501290526603175637321275183071092642391,4721985020816235739213540194724495856219,32129357318943664109058115315831388,147386503773,70581075010332554258768285504097,4615343940339763719919879950959,122688934513,563595038786295250036906746251448954,15025548778312315,28558890617733658046795812816556685,148458738322,114098475667,147386438292,122296565148254540440,127161046494980149914,1051739115552189626389147,8398524109233535368553403037,8345329897430965788102202014,4406449951108247499752920950380297294495,126372767029025149600,8371927150906203168004215457,4464937118737721602654232202078704472738,128386126751916298934,8451413137669663191098036939,1041702896537121842107101,1041729071504341245629152,121503834854666343138,126764681347112178403,123918058929422537445,4971874301383395579727426818790,8451413137669733559842214631,121936281575574475496,150607008489,3367337155829698736964179202794,68800059097207241285037682954988,69235813985132034476676201386748,20402606848,1870148244225,41945271053836209382297112546185987,69235813985132070505473220350725,2341312181351504846707599446925935919960838,70581075010332608579074835452682,4736599064843135675756150186605351342862,15623750214062864,145237971736,14981562944295706,35536663516926800410117125085893403,2221004221967079731063738576844322094957208153946329890,120674974606304744228,69235813991036703948119510979369,4736615763168766612058005986942802563884,4692738435204877347167925724912848835373,120540926766,133427139375,14730843690865456,36347989611633514874268631266464562,145237185331,135576195892,69235815202176403069772645077814,69235818830280045900932190638905,549169008486529847832570688017601348,147387618117,200237143608161020100471015685572772423222267712332,14590089022247757,2439313500914829728055489241521398810153808,15623756119839569,121900248380509000530,4736713942984869075854294350433337348947,54762345300,244597423456874819511909412645270721365,334986226591506927531424716490396046167,46710264664,36696156134956060186250135815977641193870180,127596536656289436522,249914985150582943811691784691282252652,4479511246942878440704362280019441062771,37561895626732384739211792467493757958067072,127596536630517535621,4480840718367221706647012633390079906694,1822360900487,1038482426519775446143882,36347989618887512621907166960292748,244597423575720690355786573903255999374,24015571421208787734643801228252050,1798197318564,1785849222053,1791754802086,122296560900822832039,1051739561584473791108024,301819652241779611036573086726936753138586194890,576495316749756603471949587488773067,4646336825053666954309271387596708221900,1864239780816,8451390411280832438460290015,64578777929998067599364373713890,1051739546661867618145252,69451878050254670804015633241063,1845984662505,1038482372476579113145322,8534845853138241311142155246,165902412019195650207621499668944846321343545944083905221619,196739374185455023465907422772568724468,1845986104309,4480842665478543657208400153041243837433,50132031990897181670873149237875443790066771804584003423538238333716437397003146239]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1654735484923248997765711730511255424204308880388820972784730213996648571481256523186984988701202814864955161224553483609702945293305131466918867082882331308580824036360549873355370575598984120749629231241151888441187536253739264987624269030910808983671095187381056683893627491597523366639396689189268326057644305616233878702890389629211081034042830364103687006542207109005777125923329192999576617756931713740062959120241962844600554896186995972403729635894548825687235492506644045955856320495335404296473303508412977949200601777308964768321601468658173436024831476721333637095453265953952142620565706930601065803990097809944775537305144327783118608449726560020194058988645264661403078812445715346274365478337218002816434083079612166602726488800400653426092799611368345521713456286379747798344505880471915600014589045523160655072096275805026862577020130428939358466354636863153788098718776862267811762327796604664429265670965687510113296437438022530242576451605819202267623649678777261130104028120735344902069971535567790479158834040558482133059231831696527405112656081055743656336811045377218396011849726316031233664527758790875523692018096698756319753981870637469784002352290687386453520773862645279195053595813670349816500287611115091422912950862918108040835842950879363776715701729836855111196963417250401253661999029625973181056357025805219584039117066082861433941088933113349093906498782492359498603365817737380740998921275555943942508875315792707633353191583250391462958821734120937050480570112668530461319138837284454418375356892377098183799333136423370763724701058726714539458314560370100362270104037994646719164135101921907200474818571856915667544057529788654614881219880630083378875633423290422804338482947504281035858805200885221075003655476527531635626592786230715792838426259375309467847457548819950196045556288404683371987951555921053938217438227707361602291906328418116501799202683193082257285957971369184870981947928807950833718029606868015571743134200172136597869664790184898029897233390911964338017396462255468224416672048250349792582037434068013070980069017481681975613344689555673231109766599492615550431537419038078324176288765922152122778239609256169356213744877957662512300044779105864316739772865189675989294563870192576929399404318840137976127848799987954958097444653461267686774761891848781370279148601039574466898116591335454017989822236171649140516996878742235644620554765776667838602994185127366339779891309510753885009748603189821392077920688265350424395315612428979850454865368498242513445332742311434959564236116421557196066719359139485102325372860452756631413920768818075166250955257800023089838428855942451002447801386817965128581297736328182354356765294905949799529138996244789338184589531185920938355302492007320357207529677995773515347479693914749389750342859756925048310127541447361882319081898801002598207592977734986901655344657405054928805621790202445767003122028900806602448908768135982664858336254055580977041791779690169613620815614424445522484159057991258344644020796985082501210965425520876987506045943432002008250129524964229469258511536014695810065841503504412199093931376561325426718312938482052188812249748162945724071413367961169418911739621390984849047737400897462051400976817849727800556988755142350351007355742925172638039944793124917884275655452280584110738482811558761186876213300572705859801233644276008522347711513)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1857798706209,4679299414620781895179107619188048039376575416596578682121943793993337074115739020431322897562594776644162794,271180036934751020713509114522490377453,244597423456874819511891398246761239790,1031694024579704590013681,36707436011432795785985245569103312241923315,36843219267795362675362925625846749343094025,7932994252207748413214790925,3070233959825051595828614075662,8451637450077511537241462034,14836409692427539,4833217762395335503453115127068,961890536075294134080801,4991683760158820886944415487266,25151445798269497118827035401327908,8507248037779784481425691945,4480843395645289388667508594427249661226,128386078372599272748,8156659550091542019687159096,555901857264017788823861629452129601,559471561354260482818476345678468419,15276268031677766,37572784662473815155961363322762777768858954,36843219267795323090295888164429066723497292,546815337761581840473933260875994446,8345251977951424170941322582,8318655609919902329097786711,8292059241888380487254250840,8265462873856858645410714969,8238866505825336803567179098,14735224557114717,5358039045545741793034449818975,124314375698778887522,147385455971,559878120757249813249022404493907307,4338039321449963725856814863724,4337971620718603565688125330797,37971137029051781328765050830296430,123918058931033347443,4912455596463784758257938601332,36348613544293647100473241506714998,303472702211391326654403963,303467979844908465599124864,8451637449356935600889206145,36347989608005851935651821093950850,2931588308253025844315112641924,27585869709377320450984302746441095,30506536735829361033118351235913096,40891873363221060489675868710016394,37970849813664483375029323816408459,25962603507745049944881226211825036,34400759437766595860423767918646669,24015403004543931401038843736167822,227086119719962627848437858771720322648743748140633101620892217104827985008016,25962752096817538778953089885312401,36348613544294089912409603643020690,9902581780405981551576942450090594982821729690,25962742118342495460176383590798747,321692972949234104031969997296585807261,236621000826574076888484617188686304670,3644650234838908665829292250527,3248480404358026903089244673440,3486193907448908483640414967201,3644650234838872628229737813410,3644650234838908665822849799587,3307908780684086572791647114660,3723878398533908756916214699429,3723869935610413541557664486822,4991683760158784831759117456807,4991683760158820886948710454696,3070233958939589854893708088745,288462110706147077643479683010251003306,3723878398533908756920509666732,4516285765982812925730270483885,4654951976229964090227051664814,4753999269073784576075503769007,4753999269073820604872522732976,4753999269073820613670763238833,4635142516864261006841076127154,4991675297235325671585865274803,3723878398533872701730916668852,198068764628744099781425390340964423094,4753999269073820613668615755191,4912455596463820795857493038520,4912455596463820787054957565369,4912455596463820795851050587578,29856945013239396743135804331038139,24443010694355593273983278281930270071191999932,8451637450077511537240413632,4421071459061881574354862828043381085633,14735242274248130,1762224018883,1774036620740,1810011362757,1810548299206,1834173502919,1881960846792,1894310385097,368214167494012050789658402790545659338,45434994447018386152554990564087243,44786076203709068153779755927016908,364229242558202245316536541359019759053,38803181887362579871762539768573828396357070,2809474243933392960460627292871114061387215,578212002633638396551788109022762448,4736722380576216223084564762222084167121,43486734183713736334517103643923922,38803245693227757678421519636638503999542739,2918428407213271075427887035313955492238804,146312173013,146312959446,5397653126802873961831221794264,44218069622222537542325996582737370,44218168734806821381909232891008476,7883151592712914041070687711,43893650181148394655126076870432225,359576944572955039761373216648038553059,150606419428,5556109451831402637018309694950,372866465479259256344821727501526865384,2923809119218828284184321160968188180436458,147387553259,148459656684,148460836333,5476881289317138299424765744623,148998231536,45029346254945352744076045538366962,45029465118952888198867122942449140,368881540543449450871699866070000965110,547221897164575450549104420306556407,125539552712201344505,126332283006326478330,69235813992955435547764557420029,37197079028562351521646780036110604914759167]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1177826047472031345377906397977468611475382906202525194811078543956097768759937890083175632909884356583494844438518770500909017015508214072223607594809811736270118172529792832460077843878375761155536032151506840714725608797016030719559990614821663846790565825478437666398885743192361590083355822935526809680101826311865052336129378753161642717129541774808049391785221424812950589785327983244903805411619149065330758498091857976538898403532321941146110903216969225585431087142616767054535047419470380891014474058426755120940744724625646708775427758677044468402282082337003945430030269005109133588030006702169666688346980596045718705603443891034443323953531920785502838430955922263365406135755210769674800644077017439636332062553995852055090851724195262763559463880135282136139301971221611845130163732235355991244029441897591665674619057484190453950382422871401108777046200385545197016271207884437974183888776728984974229474709441002882686426389768814294222149061588527143597828377930834466697649583578378552602770801263347496624994877938602973436591730371864129379075261758287802303173520974138275998156673984386015179406145267958442999118893543094929113407931354190162831397942963095500442059197162767064638533389676710685233101004469184212624439770697301085252591716867083441553736986411997591138017636653528115702219685735433753163441057835661862044444566488028711940051128915038053722546048507896495361401703087811557967836020675549234255932127274176243472347559943356374463290522324578962663169665781083815963553767751899891804179809387932240067693524323400450912784202768383364167716437618279761880613958490209502754440835334460080266240971475139670031465179137571506776726400261703475208080957041125034769835389818592118397803933573334179472548975698008908575304886961583025718591690560834421260934535595808794628438106257287424009692829873262263956250635354075363788860979496941235628327673378694645695143586787530729257018045977402242827416799721625194609052026083655134129325730675781448010742944351972777851684542241878378213190642466248992158498409658870214663295137040163246540201517022965148652548234261987638262328192484382876500823015825352539526354675316616688849342904503724405448724502329976063054787669749921449656373419174729381223651686244100853173860850134471814279876174726214332248054798672805834990259733546688024889631487394864661271076634649772728979720217122986605510609337189373723045178739607501009828047276578725066912558266522553670218550861850919736578261178726500731592700062660560490121983051140926667991423205872864051826903238078410790483179138494548558476987269408932092985329469221193939171278345863831024885287565941525132290555460453841413202043947141250035440309045704547545748679628352093995065694272268402267342665131573298188041871736384565403664400993639148234726877090876974191707853044408732713935698854245504404462134007328251414979649123930580556320431479472289346452039361460866434986890053167730481240190412877419800695362617189866125850365542950113201168758753687112919477307970603766917066287220712935001139140594161231871132608156924391565064986118197400564902161854230727805912055592271557022829011200150614210575373129268716879470755793019540330259107511025187849219252677117509588894878889978118037184645725579873046927582824642622012420340386767353492262226868)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [123125328637445150209,558093268712135992523297119877666307,8615846824533484254498002437,123125280256248845831,2480176932285132399456611332773360900067645808809482,36843219267795729181776880734129774940722702,36843219267795768795858137866298572786439698,554523564621892117937061686239761940,554523564621893003380777224298436118,124710789224084608539,125539504332078913053,4586521565243464228630873813984763254304,125539552713275217442,4586521565253371375722615702271308928552,127125013299914675754,127989761602974455339,118296880485785015853,119053577583770801711,119089610778836276785,120710959421247788594,36456603330494456866491788062943243155904053,120711007801370220088,120674974607915554362,120711007802981029436,2463369306589458660699948528798609049335805413267008,36472992052585609469737219363277668569781828,3049092192575986951805936803254530428999238,2967424424514961720574726897470906058249801,3010980567480841843898038847222172389316172,4476666850645769824497083455054,4476665639506340921022762554960,362231181011123784804736582377740342867,367548092994263448296351810618861721174,38620203875944978200125131056846424,34401264526975211570229864595396186,34401264526975211570229864594413148,281815159004980933183323050757121480286,36348613544294975410179332346222178,36348613544294975356125141701498468,36348613544294975410179333151954534,40729594281769365617581106336044648,25962128096456232452716146101065322,25962752021863695240988312292726380,25962752021863695186934120842270318,25962752021862809743218582783792752,25962752021863695240988311486994034,40729594281769365617581106337093236,40729594281769217737377141439010421,40729564567581497429406656335910519,297767761342142300788023589052905133688,3049100169323353699370675084865398802060922,38803229741518084215638617454737763683702396,362234994638955640049776236956856424063,2967432401262328468139465179081774431311490,2923821084786334027067485962253016234268293,29856826167367814509814035403675271,212681753306747125441132805437084669578,35988370805927258186026092163278022752966290,536331471165348426989600091258328727,220668399459952862018772237913366632092,34400878286055439148925267734697629,413067244751843924883012534374472084789309273351767702607149242028,6183161699317007378524621246236844685546866389237304326996909158079142069802675,2447661063330048512720323292452462393105862191322805,8533844406189608695457748673,576495772311708179106422151288788674,271180036964486970131713954655714940612,20320002275467012570578003116306255617656220781450991306,4391782199221073997962651449500259948241,4542522854356996415675414636410017584852,1051738321682768973371100,2554350861391875654152300898329884454935702467024613,961889959614541830657766,4601143073197098295116248308012542858984,69909257002875334939249959605994,8615847119681389467405227755,291121621600943313329662244648699139822,68344497162750221343874805241585,29856974733472189069246165476153075,4599141766563520873988071398314317289204,8534839054684247048303482618,1051739150345100408493820,547040583436076508973444239937345280,572681550304903623136531133438465802,35536604094595250968443156842616587,70580908382810644895949970020110,308732605537718295830828617617584187036691175185,4722649634814009722271933780220228704019,559878120758468183801602772959041305,1393962083591657975272665940582864705296155,20185294208052956169514641671376069242841403489130485534,212686864563100137711684613937781184287,559878120776602071095822210579633952,44866611522087620568610942036580130,297767842768886324823196557418796848931,317876188716927786579340570610501642094374197029,8425041082045989695397926694,44217574414771062262949809348253480,281815159004983351772886099363722729257,8424816769656296485252339498,8478009210553350222332925741,1038482426519775445096240,308643680251262009504464866024837362804886443829,93308788482254464936974699589363839349427368220157283531948116053956417,4601143073197098299838614790882188072770,529029348126754341461529853692057411,64571188210913269085731784070981,124710547331526498120,124710498953014875977,36723439874639152751156780302613084313065294,36483881088327079472767476226358661067151184,37692564055630341990399714064117582786500437,1413509032407838100021445211416084441129756702991619396126447452,1041729107541934894618462,317876188748829664215520444113618378507552200543,38803181887768465757996441042413848699213665,29856974723800044570458011318130530,1048517509358860717889379,69909257002875335211928843458405,576495772315336434556851234006439786,8507248038050211569595914093,38803245693227757678421519348375142498998126,8507248038050141200851736432,38803245693227757678420338630653635521320818,84777220679661965473161648715970166599701682558857,4646863663891627600460940204167673255824,124710595710038120338,334986226591490000208190409502608758688,161562561265188049754491208554901068577528052390915689519045,123125280257859655622,11098592596102721767379358857929937911194853323236267161556736907210,8369173125208409307160057807,68560266232999867395110442211281,21268923138627950267276329494016416511377334763762227158,1427333270336636261308429187454184527836573620800985802459748315,127038334782546461403468482540069190284873870167742101467906258555529666191202006377773374412898335366079158255,1309861528508219086246685302696849671665671079757285969438545906,4646878104967265400450282054610588899316,11390232969025134389494555686513374815204757315455562241409602918394,27585225986601521151303505958017019,38052336018707760306750025648216062,317875666016623903514797349782031406182227646463]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 108712611609401491304408385438319152902811084254404444475278868039532763943777112981374883310595220923408424919566754342071219540913932627592770737153700920951636539212048829809772813645000455617114044810082917006393220043534182938468985816923962773419052464503149158833651360255830920891557676593913542822648269751799819766700195245639014719628548696607564714952514739589315350307698156281782207759826681740944257856879056236778948420920944141373349777016111312942400782984918669634606337967647890011994501299568946601933610437349831827095769079758194385785330217107180182258139668770121457540192264664454658365393380979548101623854189404073081649672971422558468106273404272799753326081315491976545607390299625627105346059136169682278249483179012374268658593225782117315408282043990740645662375689636677513181994102925072835085967611926539360977399392217939966161459336926324176214792330051597244306359850336844746210829576641875882276613587413833690832876841258240810266988394937747549404290283734767492188026765811178261238438620056506076224729815857184922144140457703150023259673994619236576697927806185134668628607970384845549432835362806195496416082394864291541444788092871892914953878727143333967793705736133704987262918566341659013885957803829917599068324894182467468906350633561218705406401891507978499666610816753298654706259739504118452149653357253209931762800269280004867572192203967916475675070287188323910675598463554148194379083990074953689674835394576234009789464404379948074327023890173819290695530493958173083674901793915781022068721019937810217725231382171981867077870661601450881191687927952943976917679289384478505003093866686428594716068855806918466988354659172245522323114994468671952912363839241945688952283720490577883136685382464887184802819871845305978124384400776165350861150126969497231203592950319091752255512890462773185246238780058565181303174251589758757378715707385355766266888826849979379654371398131888178409113208807333553275875173226456667332158878997570491613037758729639623891597486584828817921850545211906841991459189361670904707561922560621078903028620550021110111642834565157837982306756565035174586399400140234248087494378431335782418330334967880095016073196077085116771090690304215489070834148387560311894047007561285507510680040035427217335597154713564661779454516356063788059154261579409956275944771763546404399473546271727591202354702842112219509711140728031446742342578583030906851203118872435612540900663087662148842724447073657800210407696820691408518746752597976201232155349141891888930949754905411156985609166879360777089435049749693635016551681799388857197497545898744120114686604539411785356267009799382085149526421851544520294682932872467148077686591066777216060930244958862143514313041370403378320895908837414995470079177273396308917465765571367225649738650142338557157206961752018759338646726298878122705417789313171396702319979813769995264220951645239162429377557075664229235716736585023147662722462137601814622742958555583813959992019835013956161795408672192024113334573505740088416381253248651049863557567064352496791616713273907287545982643101700717400201422189995689373055997161855787175301060076749989934139532889094793912869855200391465509877488749731485629693603877793646664983136800824068486785379613222584890111898679284046205996398986282923760525996087175062869543315253575594935234)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [308768000409546273583493362331122897816606578695,4722649634814009722271933780220229752853,36348613544293647100473243922864152,1508699382626204477849620033423121819631508835466483737,36348613544294089912407404619765790,570911811031784087508575155484432415,2529796759695499385814474829398592498289976410544176,319035490701515105785146853529234708529,38803245692984348953718776250015560152553525,2733314809345045519906400324229682629941391,4646867233595717843154934818883899594908,4646870803299808085848929433600125933725,570911811031784087796875900380321950,2529505155020585054420426091329334014980313973168321,38803245692984348953718776105847593370556612,570911811031785120832558426624694470,4736724327756878534389210805982197094601,2529505155020585054420346851076971222657272957540575,297767842669851121237554199064190032167,570911811031785120832488057880516994,570911811031784087796805531636144535,570911751599765191739505286534175142,20718713073371138859843858254111695044033318229324700078,38803245692984348947671785824559403101493680,10750195240802875717249189663365845424049068465,69699441624735570963333232794040,8377999072301354793726696805744980734936594736014845819698817411948625946074194391776088624830908,289507942946749451760640489481874205847617039753952015929961102694962097396167,69691377136631531492494957648330,29856964820279730161315023364266444,1390563038001208061875359297725180303364521891234787480674867667,2447661063330048514262063759587367049375124420401621,174754531312855048850378423954108767969819601805098507278807,38803229741518044597930287319503132826180056,96083462662540210616812494266969698792282879019247141701452442911513057,36707063115600229639851214179858640579697123,36961751691107740095474156452278147137772008,7880733741073656192465738217,65442650848543003074790019930605,311810386104683416773501146569926058254933203445,9634907499821318967447870773651137788180699642,25962128087993308903481781278218749,291119349327285688964126331932235635198,271180767418438417483444215831727970815]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 776320674572272616216375783059966967957076436196076571472439840018063290694170900796858428820126846093637004076243363896087557085841884604952886313813174143991310384781250918315266167476477613198985867673894816807842853149553501138464557977803800839499426763809217977042530901203779909776171326554608468857977390927712068956518948600130696258064491048759364636284906054498269868269379653236929088389353677695495929973859355346969393243648171351108375367861789261219472361578201176090177637950708062990942443330540110715860749256686334966527558205437828130230448798361160031852516584647351786453504573095545770339859925431302839527231191111181961934816508505766810769441414662665602966650269610763656221422209970249513289714280062621605722065809166690447382277593801099064449691085119759120561333797123081864525886297702325403416055415713596451931259939604570142076177509388332839437146177711620855105408525777249818607742337308376171255493239213714727049783561106228924755224345737021859984741578666546228212109686933229654960915977009114937962885109533434680547489361448704210533016274336876725628452843840099923374503646058661518753159333223971384400839650104868853743804958935345465928835348808136454774020810204419825362005772583263865188605635486694899488421215264667580315255213696826793596480438595959733836240766901031656399287779051296273390776367979765482316474020291940401654060653145179615649591508280369653813239904431057133678922384227626092650186954932348570969039933287004347070525435040894902446680033243820493711459218183227210156072961818766600484631846276874070498285934169550742729042726133620286680248277245469707453240123162056768680187240723792581624329111998493594146287559617972978326869768122998493539019768735956327201856723529668898323321444083730883904979071636220385285470234205588594504800994302290633280523407692024772886158526537124056732687309207197013575852371189202108295597769299127438122662363026187812377708703477068627155482446215257632424321861160005895608749634247019125697059922271440881006591242490275608158139035263835025376541932780096467526417767616473388988530589083861540362140528877210019962839620031312892421389657734110687709618346281309724903315237487472653999748990288225835407912066775607016404024302859806048041839125355916911783104669596897720921554500602528353740072497917927378112567413249907785414389626724617287948949302819008389052315607445386824526393143905756785247674626403557430058347858586286460967223814184250962255940014718543027588282507475110435092027366820357115218497818091057158218962264081079147197030287165648106950831343685683725706828675741322856095770561151681696332284450944386315872638306418127009227332068704569831244689977001304307743611546460795989217000059555290932680925322263919737391694701796841674762332341512399302958108001624152156355759574949466588470105189390489411778125423767732069938314948650980395738166982929235009194754734968710458152137188013905791081187931473840606378566395634352993544634008768902418359904898336)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [271180767418438420582623331999615293952,2967429076082324603288062675563905038326273,2221506862812869276928591581545175930640898,40323728131241499334022461970913802,34400957528725801172453352184945177,8615833542823565050775149083,64551337650578510377358805015070,78929697489089446493212785301772275419844631599661,1619390228035835811047954692785619718929309918994471479,11419293828651806340417814676939904665444063805,281815159094112616011870430549858425408,2221512845718262144488152022644055622818394,7879800040531506121725287003,3169205088866370713557492832860,13757311338027131986204800709333045023496250498891038497374,4446990139331046305493632948847,25962752021862662169265993644677761,11390232969025131384281635458992964435807518182871146276345943792264,4736724327786591513478630894235364530825,578198365717096877491844785788263050,8615837084598515163938790027,37212286064288032692953225855205248040278670,11502127278922880607332222499042393354603684730357877791208360745616,11577820488559656085271351081440031477832890580177022464922396760723,8451637450077652281172531868,559878120757253355600389289494289056,11391492407305896429729250165135265958258697983248719789694098971309,11097333157821959701933404198186932527067128601735993316019739400913,36348613619248818948144110744541906,29856945022911246220119567628671700,547040583465091171438376786621995735,334986226591504511008185324701949401817,40891873363220765323780489503054555,1048517509090578806643420,4446990139331046305495780432605,3367343201196612512266693286625,34401264523347696187571032771795682,38803245692984348953718776574292325509274342,528966688551307135570590763212446439,297767842154857184857697456816582466280,218001829662727834747757170540064905961,572763808951891156921604470799702765,123125231879348034286,37572784662474171687533103517520112080755439,95142064858633937796703698661946091675204995733014412653759942302472944,294861819739838949319773760677073096928016571121,8424813521786187682050579186,87903319175489314814722070197601180504292297712009523918820990838217459,2967431071953203042390838193906554774592244,2945653000470262980729182219030921609059061,3005542697048348150298736149938912814275318,3021876250660553196544978131095637688425207,294861819739838462541943273036982922192375094008,11725915898718552654981892968604165652611656469104409771956133534457,94845505444893546247897613927103385214547437216906702244630526370618106,307796251955655624610592909365736883765180734203,37572784662474458889622217725735091779246847,11390232969025185274231687227227552183348656793053865898892496837376,11502127278947592121678265029361878944296663862033152309384488000257,38312214258677607995443701296972292076444418,1393962082617963640831665121889069945690904,536268841281116102027214750977465168,68632568400292698470209100232662882180600584077433616954972712267927782438458844835196027388391693176,562238000335197785867953008392429087765279525814523079173357657771075512559985317869308185558957749804029,2529505155020604334067718745501800768363894794525694,20724111788923555055574861921288532312703846005555502079]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10646687835631337707937986547056689140757758275671719983119507238841427463222423264721329279895939227582616802369458070002049097508487277771827957145284721483001528624366624951499683173130711500261559242720428445505513179531077796594359551715513299050922384143361350981570323033732984930028547267752783331039261757540607443110904547022337240067795955272590631452269550717268848224570688183255394753915765067598205558361496626425751489962979701519111688630396503199642881115316085132378504626059922294962008727430353956309669138554791743704442465541878587293781744565474426645014187085998488999735830648527950392096693378450827561560206233503881497646994966195890238607925920119805755921060328561479275216787621933716921559347738579080464114539231092419487331519210712256134185974870151136435532907763307064887031703109067048520102442196282038779293725245150469428036410317936846983351724074601780139273893878795256178272231636188468405103126741058034468913164174588493025105079281352177496634831067034075137820063372010814116256255448304448307000374790276698962919903936354875373845066797776471676797807376445946337162380508556254718875258740907352199549929850812237213253239121835968901922257268514929064358210812281136485893884419813052148648487622251023755966226609462136118251825599523529511861092307707497197582684805578281713562153981433612840560433585889932693057243366868984824537256520262695547761651768263951794428300262512774606568012393165174407431690262112486547153147389626210174434987244822673977201674751869930213454201481534144124964006247770936807753883110008228739059753279351345086561822503826653599770817039792408933575126664041441657454976565628234604884800081924695783416233353951167247504230470023688291767260058704168505026562571792874896221029263156588773311336270948729374423640457277885466025811238419937069760616337696213844764505687111939196128603233435255047908602861186024528443307649045308639059273883546045060007937870659488928474724670617580197784540528476556605045297392937882087524123671700525323957617302308675221622333126886411845404612176877637305579266993512185311141649277986737614284954075097464989632922176028352686255547493921490376492086399665625191231881838676507854914160904019721973637686639810255045374330565849746965781530480964938049589184632880082735008471342154712684263398731860747663476340338035684720737738417181777803191833206802481242028157085371911569102437348370911565504179328588452189527257636894468705299760094481519878472205955393384455572930547894926895263229045248557077217698863023488749764409848126359882068135453624882758327651011927695279034028583232300654102681087610725171035082385310074309243612756280105376210789026529421861831232274477036602908196047504885791711658895722771804518947184545351487013993230402798535380978867738616347630651661454046414004618240671586327443736823336981209512973226246921192019990047865504152727192734806171600413288761206861339335036079978346534251173657073073115207651434615991680423707432107642601379132788261054719309749202766850473694937076335044339747298246874403113104936547660242470861342538305425588247631512894019628593565184279763103208697335687341909085159956159719832866973788603931946618043379436413322453061348)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1436888499675966909145690687292377769369737870367890490,4199373111055454801342875606133,3169280052007283877461758483582,4446990142873217510803502800218,68632568400292698470209100232662882180600584077433616954972712238683143750233755385609791498778418544,1892527067617573368068124341051637111903582436073635471338291150458105059136104099328409701884476104049,1904556946603879933652173103300784029413024867943548139738632888793359800631700666906139024358102900082,3644646609242095474844290686323,2521466940747445184898128752362395045237568123542906,679722939708658614789707942955601380103728794866806063945449357477617211718592256901008353022281439289439629695098274,1860289489543402209496529107904262550586664322850488197550081598629522597428174245,10730385641539222999478136613156968597097032360738932205229208346022,1038482426398829167844775,2447661063330052502270569667993412487579463966367144,227088439178525987826652892457332864077568329264291186061292726592058974903721,4199335635830786269336103493034,69691383182590831029883487755691,3169281252668782003083959246252,291121621600943313329644225852143148461,291119349317379750798204060474693229998,29856974733472189069246165207653807,29856964820279730161315023095766448,40891873363220322565869724802784689,197679471195780738166527039363599193942356622679474,1393956766192847453664284018181140706139571,126764632968600559028,69017936546041208619382311558581,362234994638950804198923845641690586551,2923821084786264702425285980957621883313592,126620033830674596230195255554054583179144071158823803576805659007665686911676906432528881774093372310429998528,1418091169582039409928548639903431852687848432649400615676255682,8533844848983805534306934212,15960489665327433090167792827130973853450962997751090286322878881182082611192606197542838520525593933618629,129515864765901929262304608655358916839005665563300825342547402126313435019089092040460178418064515192431156683,15960489665594525184751738174778392429948327492920324013059072892667258477576200689840323282199126162382288,82973991663654616063196770380322419261545789483136736987608066273904686872071122784463528307816041375950761467345,40891843652657903941208224650010069,5578565626521331189740015994928007135087770166684909358224507842128239106767992707180879695261672753877401738043537333721,37731392075499395319505663168591403166672565406552820064245480793324957790526412418828896411787220346399617031645,64551337650578510377358805016031,35988370805927258186017680339894020140539360,1057562725062771719807312705031601445875309399481267161415244292530724919887219912870074894664804242687730452110817,51141424388686806368749807172628996724407303719990720719973712324471251924431248868,64571149525287041417598193475052,313898260708782545712212296736509606110430076398,311559843029105508124620907691974346138872354433283216703864059909557375038784386952238966492284112691841612178890230,11614021589188713109949181965569591268836978761937410953630403632631,297767842768886324380384621056123444728,96069645652431222712730674773080982308989225027167589490479608488893946,1041729053478947349437950,38803181887768465772504731703597296830258687]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 59473715549607253382422357110784317148062745369966667610132206420501169681005675664010282537380899293285389273523079885179929229751252208400786280333341125497692430590530273897325844368648577604793067663088892701585115281231346552928590909679847708719223381282249530358077504747687285189192929832592201386848315220695280881742349803448377388680645897056208020262566853223314714562159524101237121502766134589965767637208123455540218179682487395005417259288042077138138363690621292873488846421896185107781670199565371182915309289546422858098166630248159109212769266875049506961312210660666716904094733116490433304431474023803176547914349982211774177649401976634545572144053684675200529478136991700225030869203855693656056326399082747205514404067178723047407526070310904233426572755143300884026616751146201806145393638654777735332834243722265321325072114930047876022663077259190287373234563700156897432033620413807383906679128174009788198191583044893252324563342964668724120538766469651318646220293274771867944252223910870047400851565723698689049931065568700676470567571383852139256813131952839705125219653080934421894320074262470687621568949088922413719830656050391244385040801239114969238203870081549743614624513186709681044770078751446843913697595370614366786243128536694516807361238143472148693506817481878185659599636836306325975654879538806349145048570807409061619614234073761506330964374771031606502292765886363901652525411677820111612832311027826378538572918595730841662219864597274826763687246304467981165479284625964977074044034965757931830111876263244389629787070186470498124249562949726684111489615263954816421293867030041946405262507265987113088239697993993827189001653180798792607244789097722759555135773867036284456584156168151542320771224710296130209362354803003160567706961323351947807256670266183646931205176226729147419992786449133917411998185461137977443696501293096938155602313099666986531646986909174721988840676844133789274831538291959143323899406521766651869362984414551698354282336905719792496198484358433793280116898459465955675623957782686501683443210353312565692505901658452117810715953158777869735669016081098557119590901233168665262764131158047202908918137489993929271320382685533440416116200831841805877689113388080720472470545407654189900863741915068520246560443827798914400947950975202088800819698359368021773373966767914169010302116133625821248829902892043322457610270053124577349789973207007780060029309909307109821853068455702315383401908913107839639248636712644368121646196636561355321039854258578887666408583949805117388345361290062445017070223771132240213569107475643964504455403958632002279649965131534003623151716844377443677876754342341265315696692936903835743566937066188017348373702424764155630020384675560576155036041321779263336901116878783763160931652603559379768062549245520839925651396826758103366523397246278898942992395697542319561098592554681038350875668616364876810176449471492275028024878160454142854442206525660466051309547639818392)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [38803181887768465772504731703597296829767168,35498362203394505451645706585671524855946755,1948301961099540172139623147843136456720088256561412388467148300921558860615688185370609287898563976725,37731153500126195812240535276260233368282255795237758907036277283043708978635319367954833453643159318645878922776,1393966071032206892333433952576040139660832,93546855033423901963948141558262691513805565304355,1344015915425760956764088717388100732918826883947273764,2221512845718262144489037520402789209742885,36672844929718195734998007997898278,1631361387635002802742304345586505555779840617553239591,297767842154853557047112851809169808936,124561251510153916700591542190918202492711595544566648362960480517123010925058704767097657368488900209110261290,68258553071881809945194761739698891878470283474325822793921870008622670976004030017613477154469719625583293481029499723310,1017130215942052631107335190154180570840908780484137868176284782445925024386246242636482968792371713946415743999535,5598546136248352042290824702032704095074074545872014038131933285841702443936554834231666688620302331918922935667578215985,5648980704179736975682541873360887920744576612138209809866907101399136967804071263814276949426555023939155419495170940466,125405312754712075284165377659004104129587406380072509448084750809755821674464175500330113337093264980333141555,4605853704214367446964726930120357044424486050955689705969804264945016435331828110190418470032977409303748148,124161403313238846493308281228549344113502554228685628238182668648682674371563866821996949002073521739498888757,10000216203717046931368060465416884624955756370745674562523178158081236092190179722331179379146852631553613367,68942213587457369642027597117020980119804245122394193118404048502267335851828334452308037498686589116440494589176224783928,93547390278529263265359369191034427355749378661958,3675361754941398602,1344019203804444951295654675678974344555621109795495499,37731153500122914669093863226019559287361534248799128069646639493169675981904811740603420904078136911633200553549,1037271317181203338882717655163106432739914703202234210929772123410998261461798350567591730938218964374956032499287,126620033829854377208401626082414894843974963146816365040220704344006022934273174057829115802884554869046353505,1037271372231894278185098098284359593203005041543874027083417777851677047071751035965907911382993330060912895303274,4333296167406553421493370907635430301292,15456547098871517616866427421949870180642151270367865933001156941193785507538441942852205914965884822199918,68944363455813062337321626920303094020454378237875315793901793398559384912299534690529474351154706956416285381995683487495,36348613619248818894087720539266825,126620033835322504020359155893346150411769016560199288617453741646586212577826642660337308964782061518353178383,1037390872681535517609150277928070116604317435403661879986926322542937668096579010192712844849818571098039861223189,10147000115140411508111153002716218189166736530052444554442383843801999156259842750047660566545900675493109527,9926824248005364642996514196767217842850266291092289566563575315220854560155348208472938785447328609583865625,38803199170247925010986973952662101699305248,184169367571315322725134444112179844047429137702691,334986145461851587815856669872042450725,36348613544294089948449396315561766,4391782442649632343162457560351296823080,1929710329938884570782456878912636675114586316398820082757529250767074260122493490023209425893868019498,4391782199221073989550828065497647521579,11419370060543033645108856791828147157077499695,3724005349912247896576221781809,4605900743229222344467840666598014215142304023162581171458490133934292389174131781238805681991613446008971134,11419370043260716583817042263760384773973843861,8411471669348648310472291687728600551147928929245390720621258506214060003595735713332399232360354,66314169100600856844656160382885,8136552011094319368154305875313106651955103738756783911129486054231539662012826062884023243362091189442508067109445573,21455368067083198441520316194175287551841958067609845354856253833734118024100912125880899706956035933615592887844482705684180868227038855099949055]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 41387143164589223916203745417973251487623756245055458442143329167707263149344427898330422403461192180528476337349349458311816999153401739434056074798543784721481472587303505090479920833165519686123334035885447724709037302862540942741286809566229164929116446660145543051646835477899017932763154931421496118737752329327330954010947841819795913500555110509071355388129869590736839889745274326616581073182030673160356543756982442083863446577814266615317517286844237344303844494420285732866758951554745542205135743025452467176014092144357470389126067317607913396649296035380080762915757294309873522934791149768707604661269671556537477043440351359361498723555821657032164497570801731541317791299788326255480619696859267150623399309540725455921787104050408838745285085472201083987646655602724736449821776856864308339643084747091527786418080117391553395850762964237355777668036228131968554856837903656919681716403774735642146391546676288028073932608686115045302994894422564543705904824392370155837004633265578058706936004513815186421643872197815943230358097179554653093774134039552927514794768078435848557420352030730891287357930632808719041020442400811900576765482778392067094889754885245318451702921360453974396245772141723809079109949479740536922482920013204607529379555597095705819950598457604177267747728294887798385884933730372705614436411933417162621308841693261813175713005282519694443862403691681878764138957016347782121594290039416503087612517831265236602307257499103386733422946190807893795352605519827563918372509583909308192195657087273134970178233345009311381249952544295675170348020886556158680373057353085214486875145398083850661472358003346203826296975346653534382751153500091812042517879585795533602415368488551923383584018120461524516180131021218799427826795054083128837283763632530621754258812949553344409117301878862619199039701901863151137544325398423442414757980275180511705569998278360751639510113928388514885033033144577219160915658259265239908173465310624357946797932244776525184596046329454938529234878807379803611955142231103966450077573576589840515872079647747942079338232426272269608713836670974043188789253214631836269319991583347175110303507632623283252621575815562757343828365207218582726075184857110181429161746076212570011038461866408202487556885666229874742781338059010552735732646718832891086061898039852702751150544243856296976935586358846196242137186430582960453570604621266546294155418127059093116261783301902504404193374990457649714131609940130835070744742426365438882091724569257530022740493788186629899014805258577815863595106747676723472287991024853854215909802532860371524826050481472787109956715975781981770680065890010698795143401763272979720384275048129015271744965318815702886006099178004672310279361318092709502646596287762218229895234069523157114593896710255575887589758786564888714287766905014684849061702272787203703607740554876122563665425120647160677357921173936963246544547514637979412943000366387566952917060222784574621970566243094176340383016157756)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [38803245693227757678422256947869334532694130,68632568400285735459158033226128556734189966449386923647233746817418086980618895864160480327249273316,8589247504806682855256203750,130344677828255341354812969056398708507236024236261512933641069736878821957143615342804757931955736438106071527,69691377136633296910143003402728,38313243082525698008399644209923057177960937,38313243082525767351176027209803820805759466,38313239094111395236626066630860337257161195,562242375604304359573452775720692323743284851093443840673017386285407086876000498673382530770117989605868,4660953671999422518539983993844344151584262829839707352818200875435558486072364830350565634350557027023036909,52816219448777510499701924799536762355127275313584330264018973324740588386352701945,570911791224741243513593725497483771,2604344404385332777573301389454730633615776731800063]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 798680249088959978491936379527251472454000717759359628369260720096901201802003702180797630529586087101217204765499485103115382304319677674259858443289621862644878347810925047631086209080161394765725184596222809749282727437198031836579055872149565280025983971002714543417092015506452128559138703983029579989603046915755243969173167597442328948062346135887001055004002698761474042851512199346137347210795326400414544208827952134717838292890937081653870808031115917114059962296437229609221962333929621342070000878910680362336230350780347124701159799872423469450273546498332250915387724609606866514552397729582385423762000794733369918350588920117836475411005250606587613504899167692014601299534540354765531298197020009870514118273447645453937593505905215945712789176442743425540741163060518367360915594791968254584932119946624475440705519628163937273137593163003105958461851539005019214917805961407295206295683788767469294568951662107411827535093777248777427922830880014688796804732916149273026825333573255988531989385281176473285768563791968363501387123349215555100758309722879702493202917048796580915053755291585198191917460036368240000753652123876797312751554422027970151820301624431456870232298014692048758904334570139246977283288291937387054345762440982609359425871312318040911131685433246558893265127019671098192125069449016365965708726797348553750069273043683984165487244923947180354088443875509556830208048896323113146725589061504842612811219136147154758983660959180272482093557750654136034950383417703913804105799450686670191271965481616558039603867638600497086416271298387947542498232712199445926577270036579883854380920521779039319155790401871678238600956771388323591984771585252275070865996540988458800414845889551803827166304552247950574826587760160149126652043663813433813564781831034531798789161707852953036804959700334057168750552468337907004000319730626288686253083123299655242075390165943247733761798182883607365275823138704969732085578406532319160105514164794149498191966185166370008757487540259130294493331559180273565128397303492759727956418846452095584644346010962271103247983322320365394722853268406149466313300877568858411947270776400525216847952915450671122869190565211275656740495575259956655150664178181209953242679114244457288454080379347193112153990268650105174956145634089368086812502063431233535926210990562714494547807573124837201715976914473317891495772637025273900590289286389065081388724940104342865262867417211756660149025583216264528074034449582187012241606439025582279486504241218205617758738582977347438383739997854484634394647691719132073729212084943545943419483590466978646076771335865447461267380403727990849063199764000770530653936733579136739904550649087234180788972893644763832180365005868815363649756951294542558010665820543117565061781342201609877)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [9266296646600624638929467114630735834550875218614913104737922825747026544785380931184452100892330417853669898,40891843652658051479112226904384037,297767842768886324380366606657613963816,126620040555651157005016857700727489404663701360336184946706271710409790310035095098434134363792700433020068393,15456547098604519237376313661650492467370957256042527867706575344950405306560664477129625846213014561333802,1047492174452152746443336644979568776067725748233679426418813036195520549587296882750402393870260862467829535973935,70981920000240628262419716144213463800894290128732495302288914447138624203415781626990799709423354817489192128958112571957,15456547098370895655322464121388536968258662493507857060573816448237447630705109194622368286054253083075126,2532094848802872663811825070469547865555482120734555258274754878542250172984040192977269210597007521165955783744985080376,309093609473006916969216927547552229682065688566229889924108596481292064641021515532944159656112744832269055579759166,309093609473006916969216927547552229682065688566229889924108596481289872388565519178566854128863670407739571680944703,309093609473006916969216927547552229682065688566229889924108596481292064774853209313481573582404124436753766072558144,309093609473006916969216927547552229682065688566229893219135473201859402795183658061424448558679108112106057013240386,15913070617227907440964550940218794604695200146601593021329634484849702700997362951113978459905301132976708,298786750894780988029791363946512774867257762373,14806507666799309963245636475986583191642551433971253451555290748507811329407410680916354790951682857607750,83424838409510625056552093456009976823334145905289683090711957100157047977211477009678466426141206154431688712778,84176372035998251689476727246982564672094364320940345449338290211047354865248151711586850105624332139401907905100,8153984328254087623691051603,309093609473006916969216927547552229682065688566162457146545932760130405418078831208548828285215674312112628327096917,129115362570084663024589569056516789906969065402067314251317722118967431295560187485679227987488709070112793174,309093609473006916969216927547552229682065688566162457146546055431612326661177987315114386391503428559667116399239767,309093609473006916969216927547552229682065688566189450006719243025015609953514018473167930327393060799161254319071833,1220729517055303580489265178710042059132413980449935280884562683244479737127846703121565775867314467611226,309093609473006916969216927547552229682065688566189450007723824513937369581713164741535910130656260853346460936282715,1057713141914078199801262673908021070557694787122414494523397215464656952823039941216225295163948884515354826613340,298786750894781799326175510013329732759993557597,1057713141914084214807590983044903183936940127327085642818460090900054150846404228575394089717727293644336038781534,11403541417535369738373500896007530423483001032742155930928863330136860689978979262555512452157984363823737088428978524787727411059991137,1057713031772384468651111664536795970810864718686528435098708353306431261637929110069602563841218560091402071548514,309093609473006916969216927547552229682065688566162457146546055431616711522961794226165048665057906183899372922708582,8497326630183288091520679978578980921498538034327168332536335283467110597642186297732402759404245130174281187032408679,1238647474992726014173724716954589613357387144427812477163762596052190072097287990684612795813487324537449,1211770538086592363647035409587768282019927398460996682744962726840624569643126059340042265894228039148138,11403541417535369738373500896007530423483001032739668707640549875755180254875754600342731564559378225085320216599414302387959901068567147,1037271317163285380945295211531696469433803028848940190104600083171910320560254557504573558308405772081053174964847,11285532917590948029721174500004971651594723975,1037271317181205526333784927939497221056003380744808650679077453441847969874512326035986261825344843978870314082965,126620033833135253295576143968973648184651395194846119186560522998599935796026403199944307487337836295993008810,1037271317131921024636091793698882059563096002133121156367795031473088628566867939948409572167224712374839278674849,126620033829580203202647924035448777456753800648349713971289026206668261328537328580234980599608555345295811507,45863289956765688822610425377506642921256106770829801886241281843141928154822274858647548025309982946188134119643835359404989,980154761518861400133289457308424904818810178191380078482776832509820284790967306025968497528281340334907064427488,120455109549798890975363965516207795587355742580646617988579450619064291135678363902295269403378393912847737826,125404761777505499544329580528203084292294988455280189724299165412436913797613741166857323522782481441051747302,38150833660870642437724036689595395517731799807858756416431578742915054287597221920251198221363269501205433780987057564938543208440831]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 192926659254115081066829938863601255375155570440216802992480662216120708288636637870166622369410594420776040000324502207633798456781243530883546426098376089873343724639753479093165420565845232478814726653939547832687902702453773024332682616490463414180657765486355682225866370379057346704457502466016359684686024894211329583816273728989705865976076966193230947009808080999514405044239014788266653088514582468569727183732424654002467309333476036776606124990486806742401739392725080224392906042794642032864751135480300356233702952887715293895727665257744535400411304512168201357301896874780643804333972044881810629499134264411521977124886253908468440399352586657409895037915118144116626637297603093473481014893698046081916200826447684601536633740138502080235456888027722897102797323405073166822416370016602313921640487910354318647069390330853374663767815010703115586205542378400922462110619983585907882942359028896939196091456508078948855252244014096917602248369750207594961729371937029355501982599864218909208226910676170372107588671812860892042435865330706448488741870423486313357175122641600142977379768756433895083529231624421068340354922286108213408570435616083702177128573778726158815780439776421795707507852473962286672455211928209750153356049239138358025125630708849386738061201720015834832568922474417114891586726421230562207876867941401008514597761907116107292464104870529626182895596225823549897485419036486184461068484309561642264944419210705366737043090501357980168879190629160510175425394509005346889749335677268400501613274531258395636169330301510522915424226227862288183645517666953955711051409722592553397042852736601826497302135111212952902482176322865283114766478558268745914783263908428728017182853290946659806565849358442578730737243811047586339038298975284638029972072820735925403244961059347594493636319137641972054324257301506024108464763175761529359220291936408473478574624647648631735510288949134594311131203834098740607390765268481121895160825549873956950688363725561615059798826479116218208827680280217800886826731229500115914085673921768832706148654209975377540852357891096531135018205131350196615146457353581412461554075541439866222960849579370934380714730160098733484081510661221631622431572637675594280637242527958983553313094304581452954496663360448100523534931323225079750073975654534543574737784260685453771167219106291185696221297858970156741252904691622201645527047075147875148962714747543610853232770366885727634130845410650796152770614440768260147388572849199290553105432629960761507292084947250901286783333772103365117218004860071815889324957456998802966076237697118758571183627001451194295173482501669419508208444040258817954752391516335020255533258704412474705123847969696815565347446014795616152839239787319909007145036037015995714508507303475814504310635315860347594400247308360331937858423349100196824758481639054336604542253316385972828421333429399501632767361049062458350613959455200181354954500298380749018923283982697723361376634313171508569016645178242078991598220172168477097421437783887919030139843736160164833477912618737513324301108454476285436132108858371947476297785525026143051896234814538493397334101)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8377999072300504816789038115225531752585993283410720893133261893226578844081759264925465278784831]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 320 s10 9216 (Replay.Compact.unpack 320 9216 7156770748256015606963196656127473690914236021140700879232737542646311329368200976751695242595269715769317846305921004198985707619596343985879586765523487040880946776356494023450955804909519049895368202967782278720796721226408199580649906135611026659679645723770421579242348725706990937483178880363074918428388413444420572752814836211315456995180670980208890071221614149401661718482128207729261107725902949541750414258168539172626743611841127573092151268709096645175751244292012853772933072773041222749557204151657689411666103041142481037745436615851794815244704365861001215422512428043467627344882795847149450052740835225319689389036570014485793989837263120546766405661996839171913910980267578438765458302520282478646573210162533566171981843115110458333353780750719145856081590175458444378572200849208253673645386549913426817054084946613281726504687662800695132310089879014692851089072791297750631281208947502276555193347458510424588266323930818008479156459231946184190519227397889110209173491099005049812909213624048916511791343814543681834418873237877889043927208848910084189192975098471913128990581131657906889911403032965324584332995494794231102005153084608087951143166183536543492397381821142554706284966927615004028647692866433201306101436422044457825351815608576891315660924230076586705016830862313036307958883941292714549983452051333793308666609474267105367610589257555301713042201821372127486779386427785039443619844409528778795566888093987751674307727854712094670490354944011476021242435593792510444709582003069917163888199044011268486365086713639259544365713044487188321849093672676092670413117028532956908540036361300948899649660805037614786155110254079034514958652418938732439443147382799752643947112758993111193)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496748654538735214466376748223644128911708810517742216 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))) 9535
  rw [show get s11 9535 = 3618503004345730155203496748654538735214466376748223644128911708810517742216 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496748654538735214466376748223644128911708810517742216)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b8 : f 8 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b17 : f 17 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b70 : f 70 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b79 : f 79 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496748654538735214466376748223644128911708810517742216 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496748654538735214466376748223644128911708810517742216 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=16 ∨ z.val=24 ∨ z.val=27 ∨ z.val=34 ∨ z.val=45 ∨ z.val=53 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=141 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=159 ∨ z.val=160 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b8,b12,b13,b17,b22,b26,b49,b51,b61,b65,b70,b72,b76,b77,b79,b80,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have b8 : plus l z d 8 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
  have b70 : plus l z d 70 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 5 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
  have b72 : plus l z d 72 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b8 b12 b13 b17 b22 b26 b49 b51 b61 b65 b70 b72 b76 b77 b79 b80 b86 b90 b102 b113 b125
