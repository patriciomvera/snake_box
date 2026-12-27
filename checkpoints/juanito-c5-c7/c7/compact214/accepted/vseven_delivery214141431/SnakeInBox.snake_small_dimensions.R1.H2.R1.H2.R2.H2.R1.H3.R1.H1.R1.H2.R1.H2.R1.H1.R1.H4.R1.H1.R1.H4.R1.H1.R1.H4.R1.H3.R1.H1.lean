import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 97318390292525)) (.fork (leaf 57252663) (leaf 1242968575382764907675556167798))) (.fork (.fork (leaf 4489617) (leaf 136905372803273)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 4334095) (leaf 121510062301261)) (leaf 50601672770)) (.fork (.fork (leaf 54663675) (leaf 871577491081897872010833952800)) (leaf 62127843418129)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 107212249784323)) (leaf 38521659407)) (.fork (.fork (leaf 5014110) (leaf 139105067163771)) (leaf 22541129293829))) (.fork (.fork (.fork (leaf 4424185) (leaf 132503030849709)) (leaf 448207512287)) (.fork (.fork (leaf 55974555) (leaf 1074605100974805312646807699506)) (leaf 72020360470531))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 102814740209691)) (leaf 58039191)) (.fork (.fork (leaf 4522397) (leaf 138004616012003)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4407767) (leaf 125909316427875)) (leaf 435992208065)) (.fork (.fork (leaf 55384659) (leaf 1010224360840220446634527490072)) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 114912858317001)) (leaf 44562194537)) (.fork (.fork (leaf 53778831) (leaf 140204713140347)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 4456897) (leaf 134702591025205)) (leaf 457066963705)) (.fork (.fork (leaf 56531679) (leaf 1143928535060736335292688089166)) (leaf 89619526868995))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 29 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 99517413531813)) (.fork (leaf 57645927) (leaf 2832537685053138941085243776625896084418019386))) (.fork (.fork (leaf 4497955) (leaf 138001528610971)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4407703) (leaf 124806583574659)) (leaf 53286355050)) (.fork (.fork (leaf 55024167) (leaf 985462537371051437238592258062)) (leaf 70926620696633)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 112713163448397)) (leaf 42548682827)) (.fork (.fork (leaf 53205321) (leaf 140204577906811)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4440533) (leaf 133605897822307)) (leaf 454113813233)) (.fork (.fork (leaf 56302275) (leaf 1119166712108022117865006071876)) (leaf 85221748859011))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨⟨(monoC true 20 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 106114751766673)) (leaf 58384717)) (.fork (.fork (leaf 4538825) (leaf 139103053652125)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4424093) (leaf 130303739076653)) (leaf 443509318355)) (.fork (.fork (leaf 55630449) (leaf 1049843277800734667185862017064)) (leaf 70927023808609)))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 119311441764505)) (leaf 47380054034)) (.fork (.fork (leaf 54303183) (leaf 822024830477183337389646970892)) (leaf 53332690001951))) (.fork (.fork (.fork (leaf 4473257) (leaf 136901614280857)) (leaf 461630923525)) (.fork (.fork (leaf 56892171) (leaf 1198399711211152762293703704676)) (leaf 95119232770093))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 99513654485043)) (.fork (leaf 57449295) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 4489645) (leaf 136905775554777)) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4358445) (leaf 124802288115811)) (leaf 51944013910)) (.fork (.fork (leaf 54843921) (leaf 950815326183454880137596502080)) (leaf 66528305913909)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 112707257376845)) (leaf 40266702889)) (.fork (.fork (leaf 52822711) (leaf 140203773255855)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4440493) (leaf 132506789159081)) (leaf 452503003883)) (.fork (.fork (leaf 56138415) (leaf 1104319288916514748262704726078)) (leaf 83022725570691))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 103915996946589)) (leaf 58383297)) (.fork (.fork (leaf 4538755) (leaf 138005018599603)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4407799) (leaf 128108474212521)) (leaf 440421933773)) (.fork (.fork (leaf 55450203) (leaf 1020129090227928585098253926428)) (leaf 70927023611969)))) (.fork (.fork (.fork (.fork (leaf 4260185) (leaf 118210990497927)) (leaf 45636067449)) (.fork (.fork (leaf 53975463) (leaf 757673105447744466510940487698)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4456951) (leaf 135801968418967)) (leaf 460154348287)) (.fork (.fork (leaf 56711925) (leaf 1163737994057491022557568614486)) (leaf 94018647187587))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨⟨(monoC true 22 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 100617059377319)) (leaf 57842559)) (.fork (.fork (leaf 4506057) (leaf 138003676356763)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4407731) (leaf 124808731320451)) (leaf 54494462076)) (.fork (.fork (leaf 55204413) (leaf 990414902064898750246514917392)) (leaf 70926889525313)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 114912724033677)) (leaf 43219853397)) (.fork (.fork (leaf 53582199) (leaf 140204578824415)) (leaf 44535523156041))) (.fork (.fork (.fork (leaf 4456849) (leaf 134702322065461)) (leaf 455590388467)) (.fork (.fork (leaf 56367819) (leaf 1129071441495734758279226654792)) (leaf 86322065858587))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,(monoC true 28 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 106115557138605)) (leaf 58384737)) (.fork (.fork (leaf 4555257) (leaf 139104933028021)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4424117) (leaf 130307497500845)) (leaf 445120127705)) (.fork (.fork (leaf 55810695) (leaf 1064685864255900868649226977326)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 120409073868827)) (leaf 49259331630)) (.fork (.fork (leaf 54483429) (leaf 841863304062557165278745624596)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4473315) (leaf 136904835670185)) (leaf 463241732871)) (.fork (.fork (leaf 57072417) (leaf 1228113899115955198962762645616)) (leaf 97318389293101))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(endC h 47 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨⟨(monoC true 24 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 97318524526761)) (.fork (leaf 57285435) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 4489629) (leaf 136905641074869)) (leaf 465926415121))) (.fork (.fork (.fork (leaf 4342093) (leaf 124801482793059)) (leaf 51407077454)) (.fork (.fork (leaf 54696447) (leaf 935920755438411884356153589818)) (leaf 62129856897103)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 109411004637315)) (leaf 39058595863)) (.fork (.fork (leaf 5021876) (leaf 139105067245805)) (leaf 34636696870927))) (.fork (.fork (.fork (leaf 4432411) (leaf 132505178579089)) (leaf 451026428647)) (.fork (.fork (leaf 56007327) (leaf 1084492905179650891422031331382)) (leaf 80823165411331))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 102814874558491)) (leaf 58203051)) (.fork (.fork (leaf 4522489) (leaf 138005018271867)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4407779) (leaf 127008827564131)) (leaf 437468783299)) (.fork (.fork (leaf 55417431) (leaf 1010224360840251973481320742936)) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 118207768879239)) (leaf 45099130993)) (.fork (.fork (leaf 53942691) (leaf 737863646672391243276268879882)) (leaf 53330676293663))) (.fork (.fork (.fork (leaf 4456921) (leaf 134705812644067)) (leaf 457335431929)) (.fork (.fork (leaf 56679153) (leaf 1158785629363652716749034520660)) (leaf 91818818592899))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 99517816021045)) (leaf 57809787)) (.fork (.fork (leaf 4506025) (leaf 138003407855771)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4407723) (leaf 124807926014083)) (leaf 53823291506)) (.fork (.fork (leaf 55056939) (leaf 990414901474535384244131266576)) (leaf 70926621089889)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 114912723574861)) (leaf 42817151055)) (.fork (.fork (leaf 53401953) (leaf 140204578660475)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4440549) (leaf 133606032564323)) (leaf 455321920243)) (.fork (.fork (leaf 56335047) (leaf 1129071441200555326253214793800)) (leaf 85222285795459))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩,(monoC true 28 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 106114751783085)) (leaf 58384725)) (.fork (.fork (leaf 4555235) (leaf 139104664330421)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4424105) (leaf 130306155323469)) (leaf 443777786579)) (.fork (.fork (leaf 55777923) (leaf 1054795642494563965795006758954)) (leaf 70927023824959)))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 120406926319643)) (leaf 48453926946)) (.fork (.fork (leaf 54335955) (leaf 836910939368709853920291733522)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4473289) (leaf 136903762026649)) (leaf 462973264647)) (.fork (.fork (leaf 56924943) (leaf 1223161534459014884902752075886)) (leaf 96218610196615))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨⟨(monoC true 23 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 99516339658901)) (.fork (leaf 57613155) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4489713) (leaf 138001260044443)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 4407683) (leaf 124805778268291)) (leaf 52615184480)) (.fork (.fork (leaf 54876693) (leaf 955748349207967563039883952259)) (leaf 70925010329689)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 112711552868493)) (leaf 41743278143)) (.fork (.fork (leaf 53008689) (leaf 140203907735759)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4440517) (leaf 132506789388489)) (leaf 452771472107)) (.fork (.fork (leaf 56171187) (leaf 1109271653573455062324326170688)) (leaf 85218258313243))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 106113677861009)) (leaf 58384685)) (.fork (.fork (leaf 4538777) (leaf 138005287166179)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4424081) (leaf 129207851573347)) (leaf 440690401997)) (.fork (.fork (leaf 55597677) (leaf 1049828770395719859609753681960)) (leaf 70927023743073)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 119307280507029)) (leaf 46843117578)) (.fork (.fork (leaf 54139323) (leaf 792339655980340863884071403552)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4465183) (leaf 135804116066455)) (leaf 461362455301)) (.fork (.fork (leaf 56859399) (leaf 1183547452611514839356069363806)) (leaf 95118293082253))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩,(incC true 20 41 5 (by decide +kernel))⟩,⟨⟨(monoC true 23 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 101716973658265)) (leaf 58006419)) (.fork (.fork (leaf 4506097) (leaf 138004481663099)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4407743) (leaf 125907840344261)) (leaf 434381398715)) (.fork (.fork (leaf 55237185) (leaf 1010214688548219814063071363096)) (leaf 70926889590849)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 114912724066501)) (leaf 43488321625)) (.fork (.fork (leaf 53746059) (leaf 140204578889919)) (leaf 52228882915343))) (.fork (.fork (.fork (leaf 4456873) (leaf 134702322458677)) (leaf 455858856691)) (.fork (.fork (leaf 56498907) (leaf 1138976170883411369896697168012)) (leaf 88521223381137))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 107211444477955)) (leaf 58399683)) (.fork (.fork (leaf 4563499) (leaf 139105066770555)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4424137) (leaf 132503030833297)) (leaf 447939044063)) (.fork (.fork (leaf 55941783) (leaf 1064700371882249584611865772078)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 121509793800269)) (leaf 50064736314)) (.fork (.fork (leaf 54516201) (leaf 846815668756404478836625424406)) (leaf 62125695672361))) (.fork (.fork (.fork (leaf 4473321) (leaf 136904835899593)) (leaf 464449839883)) (.fork (.fork (leaf 57105189) (leaf 1228113899115955198964373520496)) (leaf 97318390243373))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(incC true 11 22 4 (by decide +kernel))⟩,⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 97318524526737)) (.fork (leaf 57269049) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 4489627) (leaf 136905372803301)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 4342091) (leaf 121510330736797)) (leaf 51004375112)) (.fork (.fork (leaf 54680061) (leaf 911196408632676376074215096368)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 107213323526147)) (leaf 38655893521)) (.fork (.fork (leaf 5021748) (leaf 139105067229307)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4424189) (leaf 132504104607917)) (leaf 450892194535)) (.fork (.fork (leaf 55990941) (leaf 1079557465668652625655670014100)) (leaf 76425118900227))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 102814740275227)) (leaf 58186665)) (.fork (.fork (leaf 4522433) (leaf 138004750229731)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4407775) (leaf 125909316690019)) (leaf 437334549187)) (.fork (.fork (leaf 55401045) (leaf 1010224360840251973481186525208)) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 117110136316053)) (leaf 44964896879)) (.fork (.fork (leaf 53926305) (leaf 673482905652448238364382052364)) (leaf 53328528793617))) (.fork (.fork (.fork (leaf 4456905) (leaf 134705544077493)) (leaf 457201197817)) (.fork (.fork (leaf 56548065) (leaf 1158785629363639204299945443412)) (leaf 89620063739907))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 99517815234611)) (leaf 57662313)) (.fork (.fork (leaf 4506001) (leaf 138003407790235)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4407707) (leaf 124807791796355)) (leaf 53689057392)) (.fork (.fork (leaf 55040553) (leaf 990405230067978467210733617168)) (leaf 70926620958785)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 113811198713999)) (leaf 42686259806)) (.fork (.fork (leaf 53385567) (leaf 140204578398331)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4440547) (leaf 133605898084451)) (leaf 454248047345)) (.fork (.fork (leaf 56318661) (leaf 1129066605497276867736515969096)) (leaf 85222151577731))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 27 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 106114751766697)) (leaf 58384719)) (.fork (.fork (leaf 4555177) (leaf 139104127393965)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4424097) (leaf 130305886822477)) (leaf 443643552467)) (.fork (.fork (leaf 55761537) (leaf 1049843277800734667185996234792)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 120406926254107)) (leaf 48051224604)) (.fork (.fork (leaf 54319569) (leaf 827006209981051255601953816590)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4473269) (leaf 136903761928345)) (leaf 461765157637)) (.fork (.fork (leaf 56908557) (leaf 1208302022488926717672722595944)) (leaf 96216999387271))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,(endC h 38 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 99513654517813)) (.fork (leaf 57465681) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 4489665) (leaf 137997233135739)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 4366867) (leaf 124805644050563)) (leaf 52212482138)) (.fork (.fork (leaf 54860307) (leaf 950815326183454880137596502112)) (leaf 68723570810925)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 112707257475149)) (leaf 41206341687)) (.fork (.fork (leaf 53002939) (leaf 140203907735727)) (leaf 35737953542185))) (.fork (.fork (.fork (leaf 4440501) (leaf 132506789388457)) (leaf 452637237995)) (.fork (.fork (leaf 56154801) (leaf 1109271653573446052925511303232)) (leaf 85214231765019))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 105015105904783)) (leaf 58384657)) (.fork (.fork (leaf 4538769) (leaf 138005152948451)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4407803) (leaf 129207851311203)) (leaf 440556167885)) (.fork (.fork (leaf 55581291) (leaf 1030033819615609698666218127392)) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 118211393167559)) (leaf 46574649350)) (.fork (.fork (leaf 54122937) (leaf 762606125262424593148619816980)) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4456953) (leaf 135802505322647)) (leaf 460288582399)) (.fork (.fork (leaf 56728311) (leaf 1168690358751333830316596461656)) (leaf 95115071037483))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(endC h 7 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 101716973494325)) (leaf 57990033)) (.fork (.fork (leaf 4506061) (leaf 138004481400955)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4407735) (leaf 125906229502117)) (leaf 54628696190)) (.fork (.fork (leaf 55220799) (leaf 1005271996146404660473263865878)) (leaf 70926889525345)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 114912724066449)) (leaf 43354087511)) (.fork (.fork (leaf 53598585) (leaf 140204578857083)) (leaf 48934106603603))) (.fork (.fork (.fork (leaf 4456857) (leaf 134702322327605)) (leaf 455724622579)) (.fork (.fork (leaf 56482521) (leaf 1129071441495734758279360872520)) (leaf 87421576536091))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,(monoC true 29 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 106115691372719)) (leaf 58384753)) (.fork (.fork (leaf 4555261) (leaf 139105066262651)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4424129) (leaf 131405532487823)) (leaf 445254361817)) (.fork (.fork (leaf 55827081) (leaf 1064700371882249584611597336622)) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 121506840682651)) (leaf 49796268086)) (.fork (.fork (leaf 54499815) (leaf 841863304062557166928214392852)) (leaf 62125695672337))) (.fork (.fork (.fork (leaf 4473317) (leaf 136904835899561)) (leaf 464315605771)) (.fork (.fork (leaf 57088803) (leaf 1228113899115955198964373258352)) (leaf 97318390046765))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 98416693764227)) (.fork (leaf 57432909) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 4489633) (leaf 136905641205941)) (leaf 466060649233))) (.fork (.fork (.fork (leaf 4358443) (leaf 124801751244899)) (leaf 51809779796)) (.fork (.fork (leaf 54712833) (leaf 950815326183454880137059500096)) (leaf 65427854778423)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 109411541508227)) (leaf 39729766433)) (.fork (.fork (leaf 5218380) (leaf 140200686117039)) (leaf 35736342749201))) (.fork (.fork (.fork (leaf 4440477) (leaf 132505178579145)) (leaf 452368769771)) (.fork (.fork (leaf 56122029) (leaf 1084509830362490931464203714614)) (leaf 80823433846787))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 103915996749877)) (leaf 58219437)) (.fork (.fork (leaf 4530727) (leaf 138005018534011)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4407791) (leaf 128107668971721)) (leaf 437603017411)) (.fork (.fork (leaf 55433817) (leaf 1015176725534081272640691126410)) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 118209782161559)) (leaf 45501833335)) (.fork (.fork (leaf 53959077) (leaf 742796666782183246296282071052)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4456945) (leaf 135801968320663)) (leaf 460020114175)) (.fork (.fork (leaf 56695539) (leaf 1163737994057486516208356474966)) (leaf 91819355463811))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 100615582834823)) (leaf 57826173)) (.fork (.fork (leaf 4506029) (leaf 138003542139035)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4407727) (leaf 124808194449539)) (leaf 54225993848)) (.fork (.fork (leaf 55073325) (leaf 990414902064831194602836918288)) (leaf 70926889394241)))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 114912724033613)) (leaf 43085619283)) (.fork (.fork (leaf 53565813) (leaf 140204578791547)) (leaf 43432789811215))) (.fork (.fork (.fork (leaf 4440573) (leaf 133606435217507)) (leaf 455456154355)) (.fork (.fork (leaf 56351433) (leaf 1129071441495703231432567619656)) (leaf 86322065793051))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,(monoC true 28 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(monoC true 20 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 106115288703129)) (leaf 58384727)) (.fork (.fork (leaf 4555249) (leaf 139104664461493)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4424109) (leaf 130306960629837)) (leaf 444985893593)) (.fork (.fork (leaf 55794309) (leaf 1059748007188411278803332268172)) (leaf 70927023824991)))) (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 120407060602907)) (leaf 48856629288)) (.fork (.fork (leaf 54352341) (leaf 841863303177095435342177665044)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4473305) (leaf 136903762043033)) (leaf 463107498759)) (.fork (.fork (leaf 57056031) (leaf 1228113899115946189564484649072)) (leaf 96218744414351))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 99516876496949)) (.fork (leaf 57629541) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4489725) (leaf 138001394393243)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4407695) (leaf 124806046703747)) (leaf 52883652708)) (.fork (.fork (leaf 54893079) (leaf 985462536780692576485103419406)) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 112711552966797)) (leaf 41877512257)) (.fork (.fork (leaf 53188935) (leaf 140204444672183)) (leaf 35738356211743))) (.fork (.fork (.fork (leaf 4440525) (leaf 132507057627309)) (leaf 453979579121)) (.fork (.fork (leaf 56187573) (leaf 1109271653573455062324326301760)) (leaf 85221614641283))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 106113677893785)) (leaf 58384705)) (.fork (.fork (leaf 4538781) (leaf 139100905971885)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4424089) (leaf 129207986053219)) (leaf 443375084243)) (.fork (.fork (leaf 55614063) (leaf 1049843277800703140339202981928)) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 119311441272983)) (leaf 47245819920)) (.fork (.fork (leaf 54155709) (leaf 817101480593356630685620125706)) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4473241) (leaf 135804653068439)) (leaf 461496689413)) (.fork (.fork (leaf 56875785) (leaf 1193447346517305449837751713954)) (leaf 95119231787051))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,(endC h 31 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 101717107974297)) (leaf 58022805)) (.fork (.fork (leaf 4522393) (leaf 138004481728683)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4407759) (leaf 125908377247941)) (leaf 435857973953)) (.fork (.fork (leaf 55253571) (leaf 1010224359954776731096469012504)) (leaf 70926889590881)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 114912858316945)) (leaf 43756789853)) (.fork (.fork (leaf 53762445) (leaf 140204578889967)) (leaf 52229017165851))) (.fork (.fork (.fork (leaf 4456879) (leaf 134702322573365)) (leaf 456932729593)) (.fork (.fork (leaf 56515293) (leaf 1143923699357457876775989264462)) (leaf 89619258433539))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 29 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 17 35 5 (by decide +kernel))⟩,⟨⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 107211712913411)) (leaf 38118957065)) (.fork (.fork (leaf 4972590) (leaf 139105067032699)) (leaf 17044242358287))) (.fork (.fork (.fork (leaf 4424177) (leaf 132503030833321)) (leaf 448073278175)) (.fork (.fork (leaf 55958169) (leaf 1064700371882249584611865968686)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 121509793849421)) (leaf 50467438656)) (.fork (.fork (leaf 54532587) (leaf 851768033450251791294590943256)) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4473337) (leaf 136905372803241)) (leaf 464584073995)) (.fork (.fork (leaf 57236277) (leaf 1242968575345848894931856703606)) (leaf 97318390276241))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 97318390292525)) (.fork (leaf 57252663) (leaf 1242968575382764907675556167798))) (.fork (.fork (leaf 4489617) (leaf 136905372803273)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 4334095) (leaf 121510062301261)) (leaf 50601672770)) (.fork (.fork (leaf 54663675) (leaf 871577491081897872010833952800)) (leaf 62127843418129)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 107212249784323)) (leaf 38521659407)) (.fork (.fork (leaf 5014110) (leaf 139105067163771)) (leaf 22541129293829))) (.fork (.fork (.fork (leaf 4424185) (leaf 132503030849709)) (leaf 448207512287)) (.fork (.fork (leaf 55974555) (leaf 1074605100974805312646807699506)) (leaf 72020360470531))))) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 102814740209691)) (leaf 58039191)) (.fork (.fork (leaf 4522397) (leaf 138004616012003)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4407767) (leaf 125909316427875)) (leaf 435992208065)) (.fork (.fork (leaf 55384659) (leaf 1010224360840220446634527490072)) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 114912858317001)) (leaf 44562194537)) (.fork (.fork (leaf 53778831) (leaf 140204713140347)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 4456897) (leaf 134702591025205)) (leaf 457066963705)) (.fork (.fork (leaf 56531679) (leaf 1143928535060736335292688089166)) (leaf 89619526868995)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 99517413531813)) (.fork (leaf 57645927) (leaf 2832537685053138941085243776625896084418019386))) (.fork (.fork (leaf 4497955) (leaf 138001528610971)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4407703) (leaf 124806583574659)) (leaf 53286355050)) (.fork (.fork (leaf 55024167) (leaf 985462537371051437238592258062)) (leaf 70926620696633)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 112713163448397)) (leaf 42548682827)) (.fork (.fork (leaf 53205321) (leaf 140204577906811)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4440533) (leaf 133605897822307)) (leaf 454113813233)) (.fork (.fork (leaf 56302275) (leaf 1119166712108022117865006071876)) (leaf 85221748859011))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 106114751766673)) (leaf 58384717)) (.fork (.fork (leaf 4538825) (leaf 139103053652125)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4424093) (leaf 130303739076653)) (leaf 443509318355)) (.fork (.fork (leaf 55630449) (leaf 1049843277800734667185862017064)) (leaf 70927023808609)))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 119311441764505)) (leaf 47380054034)) (.fork (.fork (leaf 54303183) (leaf 822024830477183337389646970892)) (leaf 53332690001951))) (.fork (.fork (.fork (leaf 4473257) (leaf 136901614280857)) (leaf 461630923525)) (.fork (.fork (leaf 56892171) (leaf 1198399711211152762293703704676)) (leaf 95119232770093))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 99513654485043)) (.fork (leaf 57449295) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 4489645) (leaf 136905775554777)) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4358445) (leaf 124802288115811)) (leaf 51944013910)) (.fork (.fork (leaf 54843921) (leaf 950815326183454880137596502080)) (leaf 66528305913909)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 112707257376845)) (leaf 40266702889)) (.fork (.fork (leaf 52822711) (leaf 140203773255855)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4440493) (leaf 132506789159081)) (leaf 452503003883)) (.fork (.fork (leaf 56138415) (leaf 1104319288916514748262704726078)) (leaf 83022725570691))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 103915996946589)) (leaf 58383297)) (.fork (.fork (leaf 4538755) (leaf 138005018599603)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4407799) (leaf 128108474212521)) (leaf 440421933773)) (.fork (.fork (leaf 55450203) (leaf 1020129090227928585098253926428)) (leaf 70927023611969)))) (.fork (.fork (.fork (.fork (leaf 4260185) (leaf 118210990497927)) (leaf 45636067449)) (.fork (.fork (leaf 53975463) (leaf 757673105447744466510940487698)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4456951) (leaf 135801968418967)) (leaf 460154348287)) (.fork (.fork (leaf 56711925) (leaf 1163737994057491022557568614486)) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 100617059377319)) (leaf 57842559)) (.fork (.fork (leaf 4506057) (leaf 138003676356763)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4407731) (leaf 124808731320451)) (leaf 54494462076)) (.fork (.fork (leaf 55204413) (leaf 990414902064898750246514917392)) (leaf 70926889525313)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 114912724033677)) (leaf 43219853397)) (.fork (.fork (leaf 53582199) (leaf 140204578824415)) (leaf 44535523156041))) (.fork (.fork (.fork (leaf 4456849) (leaf 134702322065461)) (leaf 455590388467)) (.fork (.fork (leaf 56367819) (leaf 1129071441495734758279226654792)) (leaf 86322065858587))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 106115557138605)) (leaf 58384737)) (.fork (.fork (leaf 4555257) (leaf 139104933028021)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4424117) (leaf 130307497500845)) (leaf 445120127705)) (.fork (.fork (leaf 55810695) (leaf 1064685864255900868649226977326)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 120409073868827)) (leaf 49259331630)) (.fork (.fork (leaf 54483429) (leaf 841863304062557165278745624596)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4473315) (leaf 136904835670185)) (leaf 463241732871)) (.fork (.fork (leaf 57072417) (leaf 1228113899115955198962762645616)) (leaf 97318389293101)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 97318524526761)) (.fork (leaf 57285435) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 4489629) (leaf 136905641074869)) (leaf 465926415121))) (.fork (.fork (.fork (leaf 4342093) (leaf 124801482793059)) (leaf 51407077454)) (.fork (.fork (leaf 54696447) (leaf 935920755438411884356153589818)) (leaf 62129856897103)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 109411004637315)) (leaf 39058595863)) (.fork (.fork (leaf 5021876) (leaf 139105067245805)) (leaf 34636696870927))) (.fork (.fork (.fork (leaf 4432411) (leaf 132505178579089)) (leaf 451026428647)) (.fork (.fork (leaf 56007327) (leaf 1084492905179650891422031331382)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 102814874558491)) (leaf 58203051)) (.fork (.fork (leaf 4522489) (leaf 138005018271867)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4407779) (leaf 127008827564131)) (leaf 437468783299)) (.fork (.fork (leaf 55417431) (leaf 1010224360840251973481320742936)) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 118207768879239)) (leaf 45099130993)) (.fork (.fork (leaf 53942691) (leaf 737863646672391243276268879882)) (leaf 53330676293663))) (.fork (.fork (.fork (leaf 4456921) (leaf 134705812644067)) (leaf 457335431929)) (.fork (.fork (leaf 56679153) (leaf 1158785629363652716749034520660)) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 99517816021045)) (leaf 57809787)) (.fork (.fork (leaf 4506025) (leaf 138003407855771)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4407723) (leaf 124807926014083)) (leaf 53823291506)) (.fork (.fork (leaf 55056939) (leaf 990414901474535384244131266576)) (leaf 70926621089889)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 114912723574861)) (leaf 42817151055)) (.fork (.fork (leaf 53401953) (leaf 140204578660475)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4440549) (leaf 133606032564323)) (leaf 455321920243)) (.fork (.fork (leaf 56335047) (leaf 1129071441200555326253214793800)) (leaf 85222285795459))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 106114751783085)) (leaf 58384725)) (.fork (.fork (leaf 4555235) (leaf 139104664330421)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4424105) (leaf 130306155323469)) (leaf 443777786579)) (.fork (.fork (leaf 55777923) (leaf 1054795642494563965795006758954)) (leaf 70927023824959)))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 120406926319643)) (leaf 48453926946)) (.fork (.fork (leaf 54335955) (leaf 836910939368709853920291733522)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4473289) (leaf 136903762026649)) (leaf 462973264647)) (.fork (.fork (leaf 56924943) (leaf 1223161534459014884902752075886)) (leaf 96218610196615))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 99516339658901)) (.fork (leaf 57613155) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4489713) (leaf 138001260044443)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 4407683) (leaf 124805778268291)) (leaf 52615184480)) (.fork (.fork (leaf 54876693) (leaf 955748349207967563039883952259)) (leaf 70925010329689)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 112711552868493)) (leaf 41743278143)) (.fork (.fork (leaf 53008689) (leaf 140203907735759)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4440517) (leaf 132506789388489)) (leaf 452771472107)) (.fork (.fork (leaf 56171187) (leaf 1109271653573455062324326170688)) (leaf 85218258313243))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 106113677861009)) (leaf 58384685)) (.fork (.fork (leaf 4538777) (leaf 138005287166179)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4424081) (leaf 129207851573347)) (leaf 440690401997)) (.fork (.fork (leaf 55597677) (leaf 1049828770395719859609753681960)) (leaf 70927023743073)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 119307280507029)) (leaf 46843117578)) (.fork (.fork (leaf 54139323) (leaf 792339655980340863884071403552)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4465183) (leaf 135804116066455)) (leaf 461362455301)) (.fork (.fork (leaf 56859399) (leaf 1183547452611514839356069363806)) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 101716973658265)) (leaf 58006419)) (.fork (.fork (leaf 4506097) (leaf 138004481663099)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4407743) (leaf 125907840344261)) (leaf 434381398715)) (.fork (.fork (leaf 55237185) (leaf 1010214688548219814063071363096)) (leaf 70926889590849)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 114912724066501)) (leaf 43488321625)) (.fork (.fork (leaf 53746059) (leaf 140204578889919)) (leaf 52228882915343))) (.fork (.fork (.fork (leaf 4456873) (leaf 134702322458677)) (leaf 455858856691)) (.fork (.fork (leaf 56498907) (leaf 1138976170883411369896697168012)) (leaf 88521223381137))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 107211444477955)) (leaf 58399683)) (.fork (.fork (leaf 4563499) (leaf 139105066770555)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4424137) (leaf 132503030833297)) (leaf 447939044063)) (.fork (.fork (leaf 55941783) (leaf 1064700371882249584611865772078)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 121509793800269)) (leaf 50064736314)) (.fork (.fork (leaf 54516201) (leaf 846815668756404478836625424406)) (leaf 62125695672361))) (.fork (.fork (.fork (leaf 4473321) (leaf 136904835899593)) (leaf 464449839883)) (.fork (.fork (leaf 57105189) (leaf 1228113899115955198964373520496)) (leaf 97318390243373))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 97318524526737)) (.fork (leaf 57269049) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 4489627) (leaf 136905372803301)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 4342091) (leaf 121510330736797)) (leaf 51004375112)) (.fork (.fork (leaf 54680061) (leaf 911196408632676376074215096368)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 107213323526147)) (leaf 38655893521)) (.fork (.fork (leaf 5021748) (leaf 139105067229307)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4424189) (leaf 132504104607917)) (leaf 450892194535)) (.fork (.fork (leaf 55990941) (leaf 1079557465668652625655670014100)) (leaf 76425118900227))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 102814740275227)) (leaf 58186665)) (.fork (.fork (leaf 4522433) (leaf 138004750229731)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4407775) (leaf 125909316690019)) (leaf 437334549187)) (.fork (.fork (leaf 55401045) (leaf 1010224360840251973481186525208)) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 117110136316053)) (leaf 44964896879)) (.fork (.fork (leaf 53926305) (leaf 673482905652448238364382052364)) (leaf 53328528793617))) (.fork (.fork (.fork (leaf 4456905) (leaf 134705544077493)) (leaf 457201197817)) (.fork (.fork (leaf 56548065) (leaf 1158785629363639204299945443412)) (leaf 89620063739907)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 99517815234611)) (leaf 57662313)) (.fork (.fork (leaf 4506001) (leaf 138003407790235)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4407707) (leaf 124807791796355)) (leaf 53689057392)) (.fork (.fork (leaf 55040553) (leaf 990405230067978467210733617168)) (leaf 70926620958785)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 113811198713999)) (leaf 42686259806)) (.fork (.fork (leaf 53385567) (leaf 140204578398331)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4440547) (leaf 133605898084451)) (leaf 454248047345)) (.fork (.fork (leaf 56318661) (leaf 1129066605497276867736515969096)) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 106114751766697)) (leaf 58384719)) (.fork (.fork (leaf 4555177) (leaf 139104127393965)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4424097) (leaf 130305886822477)) (leaf 443643552467)) (.fork (.fork (leaf 55761537) (leaf 1049843277800734667185996234792)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 120406926254107)) (leaf 48051224604)) (.fork (.fork (leaf 54319569) (leaf 827006209981051255601953816590)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4473269) (leaf 136903761928345)) (leaf 461765157637)) (.fork (.fork (leaf 56908557) (leaf 1208302022488926717672722595944)) (leaf 96216999387271))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 99513654517813)) (.fork (leaf 57465681) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 4489665) (leaf 137997233135739)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 4366867) (leaf 124805644050563)) (leaf 52212482138)) (.fork (.fork (leaf 54860307) (leaf 950815326183454880137596502112)) (leaf 68723570810925)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 112707257475149)) (leaf 41206341687)) (.fork (.fork (leaf 53002939) (leaf 140203907735727)) (leaf 35737953542185))) (.fork (.fork (.fork (leaf 4440501) (leaf 132506789388457)) (leaf 452637237995)) (.fork (.fork (leaf 56154801) (leaf 1109271653573446052925511303232)) (leaf 85214231765019))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 105015105904783)) (leaf 58384657)) (.fork (.fork (leaf 4538769) (leaf 138005152948451)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4407803) (leaf 129207851311203)) (leaf 440556167885)) (.fork (.fork (leaf 55581291) (leaf 1030033819615609698666218127392)) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 118211393167559)) (leaf 46574649350)) (.fork (.fork (leaf 54122937) (leaf 762606125262424593148619816980)) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4456953) (leaf 135802505322647)) (leaf 460288582399)) (.fork (.fork (leaf 56728311) (leaf 1168690358751333830316596461656)) (leaf 95115071037483)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 101716973494325)) (leaf 57990033)) (.fork (.fork (leaf 4506061) (leaf 138004481400955)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4407735) (leaf 125906229502117)) (leaf 54628696190)) (.fork (.fork (leaf 55220799) (leaf 1005271996146404660473263865878)) (leaf 70926889525345)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 114912724066449)) (leaf 43354087511)) (.fork (.fork (leaf 53598585) (leaf 140204578857083)) (leaf 48934106603603))) (.fork (.fork (.fork (leaf 4456857) (leaf 134702322327605)) (leaf 455724622579)) (.fork (.fork (leaf 56482521) (leaf 1129071441495734758279360872520)) (leaf 87421576536091))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 106115691372719)) (leaf 58384753)) (.fork (.fork (leaf 4555261) (leaf 139105066262651)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4424129) (leaf 131405532487823)) (leaf 445254361817)) (.fork (.fork (leaf 55827081) (leaf 1064700371882249584611597336622)) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 121506840682651)) (leaf 49796268086)) (.fork (.fork (leaf 54499815) (leaf 841863304062557166928214392852)) (leaf 62125695672337))) (.fork (.fork (.fork (leaf 4473317) (leaf 136904835899561)) (leaf 464315605771)) (.fork (.fork (leaf 57088803) (leaf 1228113899115955198964373258352)) (leaf 97318390046765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 98416693764227)) (.fork (leaf 57432909) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 4489633) (leaf 136905641205941)) (leaf 466060649233))) (.fork (.fork (.fork (leaf 4358443) (leaf 124801751244899)) (leaf 51809779796)) (.fork (.fork (leaf 54712833) (leaf 950815326183454880137059500096)) (leaf 65427854778423)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 109411541508227)) (leaf 39729766433)) (.fork (.fork (leaf 5218380) (leaf 140200686117039)) (leaf 35736342749201))) (.fork (.fork (.fork (leaf 4440477) (leaf 132505178579145)) (leaf 452368769771)) (.fork (.fork (leaf 56122029) (leaf 1084509830362490931464203714614)) (leaf 80823433846787))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 103915996749877)) (leaf 58219437)) (.fork (.fork (leaf 4530727) (leaf 138005018534011)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4407791) (leaf 128107668971721)) (leaf 437603017411)) (.fork (.fork (leaf 55433817) (leaf 1015176725534081272640691126410)) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 118209782161559)) (leaf 45501833335)) (.fork (.fork (leaf 53959077) (leaf 742796666782183246296282071052)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4456945) (leaf 135801968320663)) (leaf 460020114175)) (.fork (.fork (leaf 56695539) (leaf 1163737994057486516208356474966)) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 100615582834823)) (leaf 57826173)) (.fork (.fork (leaf 4506029) (leaf 138003542139035)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4407727) (leaf 124808194449539)) (leaf 54225993848)) (.fork (.fork (leaf 55073325) (leaf 990414902064831194602836918288)) (leaf 70926889394241)))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 114912724033613)) (leaf 43085619283)) (.fork (.fork (leaf 53565813) (leaf 140204578791547)) (leaf 43432789811215))) (.fork (.fork (.fork (leaf 4440573) (leaf 133606435217507)) (leaf 455456154355)) (.fork (.fork (leaf 56351433) (leaf 1129071441495703231432567619656)) (leaf 86322065793051))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 106115288703129)) (leaf 58384727)) (.fork (.fork (leaf 4555249) (leaf 139104664461493)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4424109) (leaf 130306960629837)) (leaf 444985893593)) (.fork (.fork (leaf 55794309) (leaf 1059748007188411278803332268172)) (leaf 70927023824991)))) (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 120407060602907)) (leaf 48856629288)) (.fork (.fork (leaf 54352341) (leaf 841863303177095435342177665044)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4473305) (leaf 136903762043033)) (leaf 463107498759)) (.fork (.fork (leaf 57056031) (leaf 1228113899115946189564484649072)) (leaf 96218744414351))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 99516876496949)) (.fork (leaf 57629541) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4489725) (leaf 138001394393243)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4407695) (leaf 124806046703747)) (leaf 52883652708)) (.fork (.fork (leaf 54893079) (leaf 985462536780692576485103419406)) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 112711552966797)) (leaf 41877512257)) (.fork (.fork (leaf 53188935) (leaf 140204444672183)) (leaf 35738356211743))) (.fork (.fork (.fork (leaf 4440525) (leaf 132507057627309)) (leaf 453979579121)) (.fork (.fork (leaf 56187573) (leaf 1109271653573455062324326301760)) (leaf 85221614641283))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 106113677893785)) (leaf 58384705)) (.fork (.fork (leaf 4538781) (leaf 139100905971885)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4424089) (leaf 129207986053219)) (leaf 443375084243)) (.fork (.fork (leaf 55614063) (leaf 1049843277800703140339202981928)) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 119311441272983)) (leaf 47245819920)) (.fork (.fork (leaf 54155709) (leaf 817101480593356630685620125706)) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4473241) (leaf 135804653068439)) (leaf 461496689413)) (.fork (.fork (leaf 56875785) (leaf 1193447346517305449837751713954)) (leaf 95119231787051)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 101717107974297)) (leaf 58022805)) (.fork (.fork (leaf 4522393) (leaf 138004481728683)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4407759) (leaf 125908377247941)) (leaf 435857973953)) (.fork (.fork (leaf 55253571) (leaf 1010224359954776731096469012504)) (leaf 70926889590881)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 114912858316945)) (leaf 43756789853)) (.fork (.fork (leaf 53762445) (leaf 140204578889967)) (leaf 52229017165851))) (.fork (.fork (.fork (leaf 4456879) (leaf 134702322573365)) (leaf 456932729593)) (.fork (.fork (leaf 56515293) (leaf 1143923699357457876775989264462)) (leaf 89619258433539))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 107211712913411)) (leaf 38118957065)) (.fork (.fork (leaf 4972590) (leaf 139105067032699)) (leaf 17044242358287))) (.fork (.fork (.fork (leaf 4424177) (leaf 132503030833321)) (leaf 448073278175)) (.fork (.fork (leaf 55958169) (leaf 1064700371882249584611865968686)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 121509793849421)) (leaf 50467438656)) (.fork (.fork (leaf 54532587) (leaf 851768033450251791294590943256)) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4473337) (leaf 136905372803241)) (leaf 464584073995)) (.fork (.fork (leaf 57236277) (leaf 1242968575345848894931856703606)) (leaf 97318390276241))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x5d40be8185031a06543128423088209f414082cb034e0b6c0dc81c3039a075c0f0830103e607ec30b8203043e0cbc11283390536156c2ab829505220ca418c821306420c6c10281fd062607d4185828f06060a3425c849b03c60e7c1cd81d9052e0a4c0e784f10a0e140c0e282e50506127427985f10c0a035407680ea8c4b00040058009002a003c003801300220ef41df8485090e122409f81410082051430d817502fa06140c68195033a0694310826d04e218940d881a90c4e09f428785110aa6149428d829b052a0a4419c8225043e185c193861d03e60844140830106320b6416d81e1040606dc0d382d103ae07040cf81cd0396065c0e181d5031e0b8c0ef82c105060bfc13c81f1061207e4188828d04020a3c1cb839b062e12e413f831f086e10d414985cf098e133409185f7024e0472313c00100160ef41e0826f04e6186c0ba817d030a06340ca862104da0b2c16681a7032e0b6c0c78281030e10f4221817f04d609d40bb8149056a0a740b482a1055a056c153462580120054001800f000e004c1ed8485090e122409f81410082051411e8227044218840dc81c3039a075c0f0830103e607ec30b8203043e0cbc11283390536156c2ab85550aa60a5414885a706520c6404982130642031418d80c1040a07f418981f506160a3c181828d03c60e7c1cd81d9052e0a4c0e784f10a0e140c0e2860505ca13cc14146218002002c00480150006003c003801300220f3424284870912005c09f8141008208fc0a2823d044e088430d817502fa06140c68195079e0fa42108473087e09f414582810596069c16d81b9038607340eb81e1060207cc0fd86170406087c1978225066a0ce431083550c46184c14d855b0aae0a5414883290632084c190831b040a07f418981f506160a3c181828d0972126c0f1839f0736076414b8293039e141c28181c505ca0a0c24e84c709e617c42ec80d501da038a311c009002a001c0098011090a121c2448017027e0504020823f028a08f411382210a160a642a185410a660a5414883290632084c190831b040a07f418981f506160a3c181828d093614dc0f183b1075a076414b8293039e140c0e282e50506127426384f30be2176406a80ed01c518860048015000e004c0088485090e122400b813f0282010411f8145047a089c110861b02ea05f40c2818d032a187c28582990a861504299852f052a0a44194831904260c8418d820503fa0c4c0fa830b051e0c0c146849b03c60ec41d683a903b20a5c14981cf09e2140c0e281bb05ba06a416982cd04fe065c261818f0b6e061c064817f01da0aec06e85b104ed186e000800b077a0efc1e0826f04e6186c13683c707c20f0c138827504d60acc0a48167029a0aac14f81590549186e000800b077e0f04137827302960a7c30d827107c60f1413a826b056605240b3829d05560a840ac81548c3709cc30d82a502ce0aac0ac461f8002002c00480150006003c003801300220ef41df83cd090a121c2448017027e05041298041047e05140a382cb034e187c145853f0aaa149c28e847508e60a6c14a829104e209b419c8225043e185c193861d03e6084414081eb06320b6c0f18203037207640e181cf039a07140eb81bb03c20b740f481a903e20c2416681f906220a340cb8201051e063c18b84b90936061c160820f063e05fc13c8325057608741968277066610742028299073e0e6c14b82930a0e13ec2d880dd01e203b408880d5021a17c422b85f68c3f0004005800700260ef41df83c1090a121c244826f04e6010411e82270442187c14084a3095a134c21e843f0882110c1478291052a09ac136827104ea0ca40a48213053a0c6c1508205054e0c4c0ad81f3055a0c040b481e1056a075c0bb81cd02fe070c0c381b9031e06c40cb81a90599187e0048015000e004c0088485090e122400b813f0282010411f8145047a089c11082db0372070c0e681d703c20c040f981fb0c2e080c10f832f044a184c19c829b0ab6155c14a829106520c641098321063608140fe831303ea0c2c1478303051a12e424d81e3072e0e7c1cd81d9052e0a4c0e784f10a0607140dd82dd03520b4c166827f032e130c0c78187058205fc13c82bb0a9609dc2fd85b1021a04440784619800e004c0088485002e04fc0a0823f028a089410f8617064e18740f9821105020c0418c82d903c2080c0db81d7038207340e581c303aa06e40ef82db05fe069c16881f10612067c0fc8311051a065c100828f031e0c5c24d8187041e05fc19282bb043a0cb413b8333083a0a641cb839f04fe0a5c2e784fb021616c408880f08c2f185c10286188c3b00040058003001e001c00983c1079a1214243848904de09cc25184ad09a610f4221828f05220a541358275064e0524108829d06320a8410182a70622056c0f882ad03d205a40f082b503ae05dc0e6817f0386061c0dc818f0362065c0d4819f059a069c13e81af08f206dc14581c105fe072c0ef81d48c37000400583c104de09cc0b782b302d209d415683df02b609ac153814905420a7230bc2190426185a30cc00700261214243848903f60c4c101828f095e1354148829506320c9c1084617800e004c243848904160c6c1088291064e135c14a46158022005c11f840507ea16b2309c009002a010411e8225066a0ce414c85610535) (ReplayFast.packedGroup 5 0x9c4194861d0426087c18d8335040a0a64189853f03e60c0414546238002002c00480150006003c003801300220ef41df83c1079a12142438489027e050413782730082051411e861b02ea05f40c2818d032a188413686270372070c0e681d703c207a40f881f90402188c145853f0a4e147423a847905320a54148827104fa0cd418b82cb043e083c30b8327064a07cc1848211063e0cb40f5828d0632078c1d883ad0752080c0ec829705260c440e784f1099e0a3c0e284a10936141c28181bb05ca09d416e81a905a60b3413f81970986063c0c382c102fe09e40bb82bb056a05a4156815b054e0a8414e814904d6186430a83550506127426385f10bee035407680e68c2b185413b4619800e004c242813f0282094c0a380dd01e203b408880d5021a17c422b85f68c47002400a80070026004424284870912005c09f814104a6010411f8145028e08f411382210c3605d40be8185031a065431381b9038607340eb81e1060207cc0fd86170406087c19783350c460a641aa85430a8214f42998295052209f419483190596084c190831b040a07f418981f506160a3c181828d093614dc0f183b1075a0ea40ec82970526073c2788503038a06ec16e81a905a60b3413f81970986063c0c3817f057609dc2d880dd01e203b408880d5021a17c422b85f68c4f00040058009002a000c0078007002600441de83bf079a12142438489027e05040208145047a186c0ba817d030a06340ca819d034a188413681b10352189c13e850f0a2214f42a985250a36108c23c850d052a0a44138828b0c32142c14c8335043e185c193861d04220a0418c82d905b6080c0db81a705a207040cf81cb032e07540c781df05820bfc13c81f1061207e4188828d04020a3c1d883ad07520c5c25c849b04fe083c18f8437086a0c9414985cf065a0384091829701da049c28385030192035408e85b70be211642fb46198002002c00883bd0082186c0ba817d030a06340ca819d034a1884136829b0c4a0ce41aa82250c32087c30e828105b6069c0cf8197031e061c160817f04f20aec20282768c4b00040058009002a000c007800700260ef41df84870912010430d817502fa06140c68195033a0694310826d0c4a184c10f861703e60c040f081d7039a070c0dc81b10352189c13e853d0aa6149428d842305320a6c14a829104e20ce430e83330502087416c8325036e083c0e08317039608040ea81f903be07c417f46278002002c1df861b02ea05f40c2818d032a0b2c31381a704e20b6c22082808c4b00040058009002a000c0078007002600442428487091204fc0a08041028a08f411382210c36)) (q (ReplayFast.packedGroup 3 0x8942a983390535188e00480150006003c0038013002212142438489027e050402081450c3605d40be8185031a065431381b9038607340eb81e103d207c40fc82010c4214fc2aa85270a3a11e414d8295052209f419c83170c3e08941078355043e0c9430b8327043a0cb40f9830904220c7c19981eb051a0c6414c81e3073e0e6c10181d9052e0a4c18881cf09e2133c14781c50936141c28182e50506127427985f10c0a035407680ea8c4300040058009002a000c007800700260ef41df83cd090a121c2448041047a089c110862104da189c0dc81c3039a075c0f0850b0c460a0425184ad09a611041478291052a) (ReplayFast.packedGroup 1 0x120054001800f079a010430d817502fa06140c681950c4e06e40e181cd03ae0784310862305160c0431281f306aa185c30f821f04fa)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x10000000100002000000000001201000200000080000000040400400090010260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002000000000001201000200000080000000040400400090010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183cb001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0xa0000000 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x7ec1898203051e0c6425c849b0642189c1cc839d05260a5c260854b0a0613c428385fb017e039c08680c501da044404c80cb01fe170c30584130a9e1702313c00100160014008833b089e005c09f8141047e050c0a28343081a10a430f827f085e10dc21a85470b9602ec070810b018a03b40888097019203bc07885b70b3a0fbc1f383c90ace16ec2a5829306fa16b413b46158002000c0078011067a0d441e6844f08ee005c09f803302820a2c11f8145081a10a430e81b70382072c0ea81df05fe07cc1848301051a07841cb82f104fe10bc21b84350b96038408580ed0222031c07785a90b46120c12e857b050d187e000800b00120054001800f000e004c1de83bf079a121c24483d907ae109423b826d04de09c413e828b008208f4113822104d6052414e82a1054e056c0b0816702da05cc0bd81830316064c164861f0a161854101862709561344148829506320ca41088213064e0c6c10281fd03ea189418181bb03c607140ec81ce8c4f00040058009002a000c007800700260f0424284870912109413e804104ea0acc0ba817d030a06340ca82cb034e189c0f986130c420a442ab84d7095e0a6c14a828f06720c4c1128205043e082c19382108c430104310829b0672089410f82190426186a310c009002a000c007800700260f3424484770516010411e82270442156c14a832904260c6c10281fd03ea188418181bb03c607140ec81ce8c4f000c007800700260f34243848908ee0a2c020823d044e08840f5830103c607840ec81d7039e07340e281c3037606e416d8281095a134c148829506320ca41088213064e0c6c10281fd0c491856000800b0006003c003801307820f34242842508ee09f4145861d036e07040e581d503be0bfc0f881fb062207cc1478301094612840f0828104ea075c15981cd02ea070c0be81b9030a0b6c0c681a705960652312c00b0006003c003801300220f34242842508ee04fc0a0827d051601040a2823d0852089c30e81b70382072c0ea81df05fe07c410f832f044a0ce414d8625091a123c2508615051e069c168831106260b2c1018309032a0c64146818d06420e5c1cd82bf052609fc13c842f086e130c2a585470b9616fc05d80c5012d1896000800b0006003c003801300220f041e68485089e109423b813f0282094c13e828b028a051c20684290c3a06dc0e081cb03aa077c17f81f104ea0acc0ba817d030a06340ca82cb034e18842518613051e07cc184831106020a3410181e1072e0e7c1cd831903ae0a5c19081cd09e20a4c0e184cf037206c40d482d3059a09fc0cb842f0986063c2e582c101c2048c13c80ed024e152c063811d0bf212042d446218016000c0078011079a0f641eb842508ee04fc0a0800d04fa0a2c0a284290502163416d82dd011a06e40d482d3018a070c16680bb039a065c0eb818f03c20b04180827906160a341cb827f085e10dc2a385cc8c3f00040058003001e001c009801107821214243848907b20f5c212813f0282003413e8041028a08f4214861f04ea0acc0ba817d030a06340ca82cb034e18840fd86130406163404680c50186188c1028313051e12e425784d505220a5418c8211064e087c19a82990a6214dc3074623801200540038013090e1224020823d0416084431182950a86135c14c8291066a0c6c10f82190425188e0048015000e004c2438041047a089c1108329064e084c10f831b066a0a442a082988c43000c0078007002600441e68485090e1224227842508ee04fc0a0827d051601040a2823d081a10a430e81b70382072c0ea81df05fe07c40f9830906020a340f081d7039a070c0dc81b105b606a41698281059a128c25684d3032e0a3c1488295031e0c44160820304f20c641088327043e0cd430c8299075214c413f842f086e10d42d485cb018e03b4070461f8006003c003801300220f3424284870912113c2128477027e050413e828b0082051411e840d0852089c110861d036e07040e581d503be0bfc0f884a10956134430a828f05220a540d382d106220ca416582030426065418c831b031a084410282bf064e0c4c13c821f06120cd430c828d05320ea4298827f085e10dc21a85a90b96031c07680e08c3b00040058003001e0ef41df83c107b20f5c212826d04de09c413e81af034e0b2c0ca818d030a05f40ba861d04d6052414e82a1054e056c0b0816702da0acc0b9827502f6110c0c1828103160b640c981a505911876000800b0006003c1de83bf07820f641eb842504da09bc138827d02960a7c152815902be05941ef843d04ea0a0415882d902e606940bd82c90306064c0c5461b800e004c242848906360c64102821106260c9c14784d50529185e000800b0006003c0038013077e0cf41a883cd091211dc016802f051607cc1848301051a0e341b8861704b215dc12b85748c33002400a8041047a089419a83390532158414d46178022113c00b813f028208fc0a2840d0852078417b82f105120a1c23284710906167c2d480db01da031a30ac0010016000c007800700260f342428487091211dc1458041047a089c11084a109561344221828f05220a54140832905b6084c0dc831b038608140e6831303ae07cc18081e08c27001c0098485090e1224020823d044e088425184ad09a60a3c148829506260ca410282130635) (ReplayFast.packedGroup 6 0x8a414c83b5045e14c429b860f01ae043c09d80ed022204f407380fb025e16a4123842f0c4209fc1a683ab075e0a4c14b85030be2115c2fb83f9098212fc2b6827906960b0413b817d05711886000800b0006003c003801300220ef41df83c1079a1214243848907b20f5c2128477027e0504129826d04de09c413e828b02960a7c152815902be05940208145028e08f421482270442187c1ef843d04ea0a04158817302f6060c0c5819305921854311820503fa07d418181e303b2073c0e281bb05ba189c148861d03f60c4c101828f063212e426a849b04220a5419483270642087c19783350c320a6429885370c1e035c08780ed0222039c07d82d105a60b6c16581b9032a070c0c681cd057e075c13c81e106020c2c14683b1075a0a5c1498503098217c422b85f68c3b00040058009002a000c00783bd077e0f041e683d907ae109423b826d04de09c413e828b02960a7c152815902be0594020823d0c3a06dc0e081cb03aa077c17f861f07be10f413a8281056205cc0bd81830316064c164861503e60c24180828d03c20bdc0eb81cd05d2070c0dc82e305b6069c16882cb032a0b140c68185057e05f413c82b90c42087c19a8619053215441d485430c35188600480150006003c003801300220f342428487091211dc09f81410516051430e81b70382072c0ea81df05fe07c40fc82010c2a189c1488317041e18842a8855b0b0a186414a804900c601e4192832700ba01b403d832d04220c7c02a806700e20c641018311051e12e424d8617071e0e4c149829709e2141c28186250c25185e0058003001e00441e6844f08ee005c00e813f006600d40a0828b047e051420684290c3a06dc0e081cb03aa077c17f861f04fe10bc21b84350a8e172c05d80e1021603140768111012e031c07785a90b3a168c12f8245082e11941f383c904ba185c13d82890b760e1c2be854906ee0a12310c009002a000c0078007002600441e68485090e11dc00b813f02820a2c020823f028a08f420684290c3a06dc0e081cb03aa077c17f81f10c2a189c14886210a56150c26a852905320a3c19a831104060c641088217043a0cb4199833905360ea41d8827f052e10bc21b84350b96038408580ed0222032c07785c30b461044279827706aa0a0a310c003001e001c0098011079a12142438489084a11dc09f814104a60a2c0a28147085218740db81c1039607540ef82ff03e207e410086150c4e0a4418b820f052a0c941938211063e0c641018311051e12e424d861b07520e3c1c986190c220a4c19685310a6e130414b860f0a06035c08780ed0222039c07d85f708ae17c230dc0150006003c008844f084a11dc09f8141028a1034214862704fe10bc21b84350b9602ec07080c501da02ac063860d0a6216a2313c0010016002400a8003001e001c0098011077a0efc1e083cd090a122422783d907ae109423b813f0282094c136826f04e209f4145814b053e0a940ac815f02ca01040a28147047a1034214861d036e07040e581d503be0bfc0f8861f07be10f413a8281056205cc0bd81830316064c16486150c46081429085230a82155c26b84af05320a54147833506220c4c10f820303e60c24193820906020a3418f820f03c20c940eb821d065a073419981c3067206e414d82db07520ec41d682d1052e0a4c13f84f1098610bc2e580e1024603b409380c7023a16a424085f88c2b002400a8007002600142428487091204fc0a080410286142c1d383a507460e2c30a86270522155c26b84af05360a54147833906260894102821f04160c9c10846278c4e0864109861a8c2b00040058003001e00441de83bf07820f341ed844f07b20f5c2128477002e007409f80330282094c136826f04e209f4145814b053e0a940ac815f02ca08fc0a28147081a10a430e81b70382072c0ea81df05fe187c1ef843d04ea0a04158817302f6060c0c58193059207cc1848301051a078417b839703ae073417481c303720b6c0d382d1059609fc0ca82c5085e10dc0c682bf04f2185421a80550b96017405d80e10216011c06280ed0222027c05180c701de16a42ce85a308fe1204122841708ca0f24223825d04f60a241b883870afa0ddc14285e10bbe15242f6461b83f6186c10146278002002c00480150006003c003801300220ef41df83c1079a1214244844f07b20f5c2128477027e0504129826d04de09c413e828b02960a7c152815902be05940208145028e08f42068429044e088430f83df087a09d414082b102e605ec10f832f044a08a419c822d046a0a6c2ad82950652084c18d820503fa07d418181e303b2073c0e281bb05ba189c16d81b9038607340eb81e1060207cc18581fb06260a34101828f072e0e7c1cd83190972126c14b832109e2141c14985030c4a184c13c82bf031a065416582d304fe10bc26185cb0bee038424080ed018e16a2309c0110982152c2fd46258002002c001800f00220f64212813f0282050c0a2840d0852187c1ef80bf01ce043406280ed0222026406580ff0b86182c209854f0b81189e000800b0006003c003801300220ef41df83c1090a0f641eb8425027e0504136826f04e209f40a5829f054a05640af81650286051420684290c3e0f7c13a82b102e605ec0c1818b03260b240d382d1059606540c68185057e05f413c82b90c2a)) (q (ReplayFast.packedGroup 2 0x94c136826f04e209f4145814b053e0a940ac815f02ca01040a18145028e08f42068429044e088430f83df087a09d414082b10c2a188c10281fd03ea0c0c0f181d9039e07140dd82dd03520b340cb818f0c4e0a4430e81fb0626080c14783190972135424d8211052a0ca41938321043e0cbc11283350c32) (ReplayFast.packedGroup 1 0x400580090006003c0038013000a00441de83bf07820f3424284870912113c1ec83d7084a11dc00f813f0282)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x10000000100002000000000002201000200000080000000040400400091010260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002000000000002201000200000080000000040400400091010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183cb001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0xa0000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x5e40c0818903220b1c16481a303260b5c0c581b5030606fc0bd81c902e6074c0b681dd02ce0bf4155828b08ee09ca310c0150006003c003801300220d041e583cd090a121c2448017027e050411f81450c32055c311817102f206040c481910c42068c16b81b5037e07240e981dd0c3609f431681ef0c5e0a2c18081e103ae07340e181b905b6069c1658195031a06140be861d0522148426b84af0a3e0a541478325041e0824101831103e20bfc0ef81d5039607040db82d9034a0b240c9818b03060af40bd827902e60adc158827702ca104420e8405055209cc227842907b20f5c2db80b701920314076808d01ba18541fa85ac8c3b001c0098489027e0504129814706321874101828d0c4a0d8c1b381f10c4e0a541928629041e0c5c100462f801200540038013090e122409f814104a6051c293851d052a0a4419283190c3a083c101828d062e18941b18367040207c40f481e103ae07340e181b905b6069c1658195031a06140be86288c5b000c00783cb079a18640ab81e705fa077c14581d508ee072c13981c1055206dc0b282d9056206940b982c902f6064c0c581828c53000400480150006003c003801300220d441a08353079a121400b813f0282094c14b823f028605140a381f7061e07fc1478315097212bc24d820d06460cac111862b02ca0ac40b982b902f609dc0c182bf083a062c13c8193080a0b240d282d9036e0b8c0e082830396127425481d505e216c40ef82f7016a037409982ff018a03b409e828b011a0354098853f0aaa11d423986150be21364271828706da18a42bd823504520cdc199829b0a160a62315c0010016002400a8003001e001c0098011077a0efc19d835106820d4c1e583cd090a121c2448017027e00a40a08253047e050c0a281470c32055c311817102f2057c154815904e60f641eb847704e209b414582a505fe05440ef82f5053a07541778149039609ac0e081b705c20b6414181a5093a0b240c9818b03060af40bd8279056e09dc20e8405095216c405a80dd02660314076813d0156035409885f109b214dc271860d050e15441b686290af60154030807300ba01b403d8045009201ac03b85850b020e941b7857104a215ba314c353002e00cc11f825d06d6175c23482888c4f002400a8003001e004c008834107960f3400b813f028208fc0a2861902ae188c0b881790a56149c294828b05fa0bfc0f781df03aa072c0e081b705b2069416481930316060c15e817b04f205cc15b82b104ee0594208841d080a0aa4139842907b20f5c2e180b901960314076808d01ba18541fa85ac8c4b001c0098485091207e41888201051e0c5c26a820f064a0a5230dc00b00120054001800f000e004c008834106a60f2c1e68485090e122400b813f0282094c11f8145028e18640ab850f0a22149428d8423084211e4212850d052a0a441458273064a0bf4154820f03de059418b82b1040205cc0fc830f02f607c414782ff0972126c0ef81d5039607040db82e105b20a0c0d2849d033a06540c68185057e05f413c82b904ee107425484050b6202d406e8133018a03b409e808d012e032409886150b6e0fd422a85b9088a1752309c0010016000c00783bd077e0f041e583cd087a10fc22084430c2609ac136827104ea07bc0a481e7053a077c0a881d5054a072c0ac81c102be06dc0b281af0562069c0b9817b0306062c0c9861f04fa11e4212828b04e60bf415581dd02ce074c15981c902ea06fc0be81b5030a06b40c681a5033a065230fc003001e0f2c1e682cb059206540d2818d035a06140da817d037e05d40e482b303a6059c0ee82ab05fa09cc23b828a8c3b000400583bd077e0f04311817102f206040c481910c3a0a0421e843f0882110c135826d04e209d40a48621053a068c0a881ab054a06cc0ac81bd02be071c0b281d10c3e076a30ec0010016000c007800700260f041e583cd090a18640ab862302e205e40c08189032206640d082d50c3a06cc10081bd03f2071c18381d103ce076c0ef861b03aa0c140e5830f03820a3c0db84a105b209d40d2862103460b5c0da81bf0392074c0ee82fd051611dc23c827304fa0aa4164816503260ac40c58173030605ea311c00100160ef41df83c10c32055c0ae816302d60abc0b2827502be0f7c1f083e302b209ac1368271054a05240a8829c8c43000c00783cb0c32055c0cd82c7032609f40c58425030609cc0bd82a902e60ac40b2461d801200540038013090a122418b820f064a0a5429284d504fa0a3c163861d0346077416b81d3036a07240df461f8002002c001800f07820f34221861304ea0c1415881e505f605cc0ee828b02f6074c23c8183039209f40c581bf032606d416481ad0349187600480150006003c0038013079a122418c83170406083c1888325060e0a5417e85270515186e001800f079a079417d81dd0516074c23c81c904fa06fc16381b505ae068a30cc00100160ef41df815302a218640a4826b07860f14136827102960a8c0a746198002002c1de83bf029a0a740a7826d05460f1c1384617800e004c242848703f60c4c101828f063212bc14846158016001c0098485090e122400686130b1a128425584d1051e0a4414a830f064a080410783168c27001c0098485090e122425184ad09a60a3c1488295061e0c94100820f062d) (q (ReplayFast.packedGroup 5 0x6dc17181c10506072c0ea82f103be0bfc0f8830903f20c441468201051e0c5c25c849b093a0c7c317862b05320e9c1d1839b0526131c26685f701ce0434076811101aa03d42f885d909c609742bd82868c57002400a80070026121409f8141052e01040a28613065a089419c85610a6e0a6c1d68293098e13342fb85f101ce03b406a462f801200540088297008208f4309832d044a0cd419c862f0532158414d83ad07520a4c261827e8c5f00441cd83970526130c13f46198002002c001800f000e004c0028011077a0efc1a083cb079a129400b813f02820a5c020823f028a08f430c81570c4605c40bc8613065a0cd4316828b03060af40bd827902e60adc158827702ca104420e840502be0aa40ac8273089e10a41ec83d704e209b41528151053a0524135843d07ea16b405a80dd01e203140768111014a032406a80d70216043431785ef097216dc1f7862b03f2080418b831f0c3a07040e581d503be0bfc184828d0c2a0a6429b85310c1d18560048015052e0104309832d044a0ce4285839b05360a4c265854b0bf518760008009000e004c002833b06a6121409f8141052e01040a18145047a0d0c311817102f206040c481910c260cb41128335045208b4310827d058e06dc17082d905060b3c24e84a90be214dc14c83a50716159c1a4827f085e172a315c13f0282094c0a3862104fa07c4183828d06c60d9c315462f802a004c00885210a3e16da30dc0010016000c007800700260ef41df83cd090a121c2448297008208f4113832f0c5a0a2c245848d091e128425584d107be0f841f1828f05220a54135826d04e20c9c0a48211053a0c640a88203054a0c440ac81f10c3518b60048015052e010411e8613065a089419a83390a7e155414c850b0535186e001800f00220d041e58017027e050414b8041047e051411e862302e205e4309832d066a188413e82fd05fe07bc18381df061e0a340ea820103960c5c0e0831f036e0b640d282c90326062c0c182bd02f609e40b982b702da09dc0b3841d080a0aac2d6827301ba113c21480ed019216dc267853305260e6c14c46218012005414b8041047a184c1968225066a0ce429e85530532142c14d46138002002c001800f000e004c1de83bf07820f2c1e68485090e122410b82110416081430b81f30c260a043108275094212ac26883df07c20f8c1478291052a09ac1368271064a0524107829d062e054410082a5061e05640f781e703be07540e581c1036e0b640d2861b04fa11e4212828b04e60bf415581dd02ce074c0b681c902e606fc0bd81b503060b5c0c581a30336064a30dc003001e0f2c1e6862302e2) (ReplayFast.packedGroup 4 0x124c24b84ad09a610f421f844108860a4414a826b04da09c413a83270292084414e831902a2080c152831102b207c40af82ff02ca077c15881d502e6072c0bd81c1030606dc0c581af0326069c164861f0596069416881ef060e06540d6830f051a06341708201030a0a0c18b817d063e05d415c862f056609dc0b382ab04e6113c2b085330a620a6c1d68293098e13242fb85dd01ce03b406746238002002c00480150006003c003801307820f342438297008208f4113832f0432084c311817102f206040c481910c260cb411283350672188413e82c7034618b414582d7036a06fc0e481d303ba0bf430d82750c560a6c28582990a861504148831b040a185a315c009002a001c0098487052e010411e8227065e0864109855b0aae0a4418d82050c2d1866000800b0006003c003801307820f342438297008208f4113832f0432084c311817102f206040c481910c4209f416381a30c5a0a2c25784d509461284148828104ea0c6c16b8205036a06fc0e481d303ba0bf430bc0010012000c0078007002600441a88353079a12142448017027e00cc0a08297008208fc0a2823d044e0cbc309832d044a0cd411482350c4209f4316828b052a0c9c10883190c2e080c0f9830103c2075c0e681c303720b6c30c818b03260b240d282d105b2))) (q (ReplayFast.packedGroup 3 0xa3c31182810926125425684d3087a10fc220844305220a54135826d04e209d4193814904220a7418c815104060a94188815903e2057c17f816503be0ac40ea8173039605ec0e08183036e062c0d78193034e0b2430f82cb034a0b440f78307032a06b4187828d031a0b841008185057e0a0c18b817d04f20c7c0ba82b90c5e0acc13b8167083a0aac13984290c360a64285839b072e0a6c149827f0a8e131c26485cf0baa042c08880f48c3700040058009002a000c0078007002600441de83bf07820d041a983cb079a12142438489052e010411e8227065e184c19682250672188413e862d0516186414786230502) (q (ReplayFast.packedGroup 1 0x4c00883bd077e0f041a0835307960f3424284870912005c09f8141052e010411f8145047a089c1978613065a089419a83390c4209f4316828b0c32) (ReplayFast.packedGroup 0 0x800b00120054001800f000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x10100000100002000000000000210000201000080000000040400400080120260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10100000100002000000000000210000201000080000000040400400080120260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x67a)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x200220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x8f4207841b09b618840b9817b0306062c0c98629042207e431182010502187413e82c9034a0b64309829106320c5c30a8203041e078418881d7051e073425c84d503860a540dc82e3064a0b6c141832d034e1274112833505960ce40ca829b031a15840c2829902fa0e2c15c861704ee0fe425485b10be2037407680d48c27002400a80070026121424482970082155c26b84af05360a54147833906220894101832d04120c94107462980120054003801309120a5c020823d044e0cbc10b83270c520cb414a850b044a156c19c829a8c2b002400a8003001e001c00983cd090a122414b804106320c5c101820f03f60c440f9828f0602135414582950aaa0c9414d832d0672089230ec009002a001c009848709120a5c02085530a4a146c14d829505220ce418b8225041e0cb41924623800e004c2428487094612b4147829106220c6410146218002002c001800f077a0efc1e083cb07a604fc0a08271028a10341398621029e0a8c0ab82a902ca05b4158816704ea0aac1ef83e102b209ac13682a50292054414e46178002002c00480150006003c0038013000a00441de83c1079a121c244813f02820a5c0208145047a118c113832f0c2e0fbc1f58565008601f4043805d0102022c025805300aa015c03f80830b0a0e9c1d18623051a187414386150422085c193832d052a08942ad833905351856000800b00120054001800f000e004c1df83c10796121c24483d3027e050413882970082051420682730c42053c1518157055205940b5817102f206040c4819103320684105820503fa0c2c30a81e105e2072c0e081b70c260a0416a82d9036606940de81c705da077430f830703f2186c1008275056205cc0bd81830316064c164827d0aa6149428d829b052a0a4419c8317044a083c19683248c27001c0098485090e128c2568619051e0a440ba831902fa080c0c28311031a0c1c0ca81e7033a077c0d282ef035a07240df81b48c2f000400580090006003c0038013000a0efc1a883cd090e122409f8027005a05041298143028a051c2318617074a0e0c224844b0b0a012403c805d00f6014402a805900b601c42c5858906c6093c309834506ba15b42c0840b0c52084431282870af20dac12b85748c53002400a80070026122414b8041047a089c1978217064e0cb414a83350a860a62312c003001e001c00983cd090a121c10582050c4a0a0425184ad0c320a3c1488175063205f41018185062206340f8819503d206740f081a505e206b40e581b5038206fc0db81c9035e0bbc0d381df05960bfc13e847905151896000800b00120054001800f000e004c1df83cb079a121c24483d3027e050413882970082051420682730c42053c1518157055205940b5817102f206040c481910332068416a81b3037a071c17681dd0c3e07bc0fb81ff0c4a09f416381a305ae06d40df81c905de077c31481f105fe0a2c29f85550a4e147414c829b052a0a4419c83150666083419583228c5300040058009002a000c007800700260efc1e083cb079a121424383d3027e05041388145081a09cc310814f0546055c154816503f2186c1008275056205cc0bd81830316064c16481a505b206dc0e081cb05e2078431382910a3a12bc145828f06020c4c0f9462780120054001800f000e004c1e6848509120a5c020823d06320c5c101820f03f60c440f9828f0602135414582950a7e0c9414c8335065918960048015000e004c2438489052e010429e85530a4a146c14c829b052a0a4419c83150666083419583228c2b002400a8003001e001c00983cd090e07a41808309051607ec28e820306320a4230bc00100160024001800f000e004c00283bf06760f2c1e6848709120f4c09f814104e20a5c0a181450686118c20682730c42053c1518157055205940b5817102f206040c48191033206842b3804d00be01d4044822d00ba01b403d808b04520114024806500d201cc04282250b0a0cb41d383a3042e0844105820503fa188c146861d06160a1c0f581e305e607340e181b90c2e06540c6818502fa05d430c828105aa18540d9861f037a077417681c68c4700040058003001e001c00983bd06760d441e68487027e00a40a08253028e0d8c1b385630ae20d5c128856e8c2b00040058009002a000c007800700260efc1e083cb079a121c1e9813f028209c40a2840d04e618840a782a302ae0aa40b2830b060e07e430d820104ea081c158820d02e618540bd827d0306062c0c982c9034a0b640db81c103960bc40f081e906020c2414581fb0a3a080c18c82908c43000400583bd029a052c0a4826d078609aa30fc003001e0f340f382fd03be0a2c1778479039209f40df82c7036a0b5c0d1461d80020d441a9813f006605040a284630af615e412e835b0afd186e0038013090a121c25084ab051e0a44188831904051866000800b0006003c1de83bf07820f2c1e9813f028209c40a2840d04e610f421f844304d609b413a8149053a0acc0a88167054a0aac0ac4617800e004c2428487033a06940d681b5037e072417781df03ce0c1c0fc8201040e083430a827d0596069c16d8281094612b4147829106220c64101461580120054003801309120a5c2a9852505360a5419b832304460caa309c001000a0cec09f814104a6050c0a38343009601342b184490acd) (ReplayFast.packedGroup 5 0xc0078297008208f4309850b0a7e11e414c827d066a0b2c19681a7064a06bc10781b7062e070410081cb061e07540f781e703bd187600480150006003c003801300220d041a983cd090a121c2448017027e050414b8041047e050c0a2823d081e106c26d862102e605ec0c1818b0326066c0d186130a160b5c16d81b5034e06fc0e481d303ba18741488615051614fc293847905320a5413e833505920b2c19681a5032a0c9416c818d041e06dc1718185057e0c5c0e0828302fa09e410081cb0572075413b81df080a079c0f7830f051e12e424e84a90be216c406a80ed01b918560048015001e001c009801106820d4c2448017027e050414b8041047e050c0a2823d081e106c213862102e605ec0c1818b0326066c309850b05fe0bf40ef81ef060e07540fb828d039607fc1d683a903820c540db82e105b20a0c0d282cf033a0b2413f819504fa0634288853d0a4a061415f8299052a05f413c8335057210d419682770b9e0c94085831d02220a4c07884c90b61187600480150006003c1e6862102e605ec0c1818b0326147428d828b04fa0bfc16481df034a075416c81cb038206da309c009002a000c007800700260f34243862102e605ec0c1818b0326184c0f881e903c2075c0e681c30372187413e82c90c2a0694148851d095a0a2c14082ff05b2077c0db81d50396070230ec003001e001c009801106820d4c1e68485002e04fc0a0823f02860514207841b09b618840b9817b0306062c0c9819b034611e430e828b04020bfc0ef81d5039607040db861705020b5c16c81b505c206940df8283033a07240ca81d3031a07740c282bf05fa05f413c81ef05720c3c13b828f080a12e424e84a90be216c406a80ed01b9185e0038013090a128c30c828f02ea0c3c0be81ef030a0bf40c681dd032a074c0ce81c9034a06fc0da81ac8c2b002400a8003001e001c00983cd090a122414b80410c4205cc0bd81830316064c16481a50c2a0a0425184d30c320a3c14a817502fa06140c681950596069c0d781b70382072c0ea81df03ce0bfc0f7828b061e1554100829b062e0ce41078225065a0c9230ac009002a000c0078007002600441a08353079a122400b813f02820a5c020823f02860514207841b0c4205cc0bd82db05b2069c0db82e3059607041418195039606340ea8185057e077c0be827903ce0bfc15c81ef060e0a2c13b81f7051a14fc2aa8527080a07fc14d8295062a0ce4106822506460cb4195832506660c7414c839b0526133c26484c70b6217dc07881110219184e0048015000e004c002801106820d4c24284870912005c09f8141052e010411f8143028a)) (q (ReplayFast.packedGroup 3 0x7e431182010502186413e82c9034a0b6418c86270406078418881d7051e073425c81c303720b8c16d8283034e12741658195031a061415f817d04f20ae413b8405095216c42f880dd01da035230cc009002a001c009848709120a5c020823d0c26142c30e81f9040214f4292851b05320a541488335062e0cb4192820e8c3b002400a8003001e001c00983cd090a121c2448297008208f4309850b03e207a40f081d7039a070c0dc861d0502128c25684d30c320a3c148829502ea05f40c2818d032a185414582ff0c2e077c10081d5062e072c10781c1064a06dc19681af066a069c14c82cb0a7a09f230ac009002a) (ReplayFast.packedGroup 2 0x1200540038013090a121c2448297008208f4309850b0c3a1884148854109ae12bc14c8295051e0cd4188832d04060c9410782088c43002400a8007002600441a08353090a005c09f8141047e050c0a2840f0836136c310817302f6060c0c581930c520844309850b0c3a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x10100000100002000000000000221000201000080000000040400400081120260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10100000100002000000000000221000201000080000000040400400081120260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x67a)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x200220 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x64c17f82c903be06940ea82d9039607040db462d8002002c001800f077a0efc1e083cd04e618540ab82a902ca079c17e81df0516075423a847308f2072c138826d04fa07040db81af034e0b2c0ca818d030a05f40ba862b05020b640d282c90326062c0c1817b02e605b4158816704ea0aac1ef815904d60a940a48151053918ae000800b078209cc21e844304d609d40a482b3053a059c0a882ab02b20a92314c01106820d4c00b813f028209cc11f81450c2a055c154816502d60b6416b81a5059e0b84164827f0506064c21b84c3098e062c0c1817b056e09dc20884c90bee16c4086811101e1189e0048015000e004c2428489008208f40fc8201062e186414086250a82135c2578299052a0a3c19a8311043e080c193821106311866000800b00120054001800f000e004c1de83bf07820f34242848904e6010411e82270442128c269843d087e1104221828f052a09ac136827104ea0c4419481490406084c14e8319063605441088205054a0c9c1898159043e0c24155833502ce0a64159853f0a7a05d4145827d02fa0bfc0c281df031a07540ca81cb059607040d381b7035d1896000800b00120054001800f000e004c1e083cd090a12241398041047a18540ab82a902ca187414a85430a4e149426884d505320a2c13e8275051e0cd4158821f02e608640bd821303060c6c0c5820503260c4c1648309034a0bfc16c81df036e07540e581c08c3b00040058009002a000c0078007002600441e0834106a60f341ed848504e6010411e8227044218540ab82a902ca05ac0b88179030206240c8832904260c6c10281fd06161874145830103c2075c0e681c303720b6c0d38625051e0c4c188830904060bfc18c81df04220c840ea83270526072c10f84cf03820cd40db829905b214f40d2827d058e0b240d182cf03260b5c13f818b05c2130c0c1828302f6131c0b982b7056209dc13a84c907c20f8c2fb85a7017e031404946258002002c0048015001e001c009801107820d4c09f814104e601040a2823d0c2a055c154816509721354250849b04ea0ac40b9817b0306062c0c9819b03460b5c30b850f0a2214f414c8335043e0c9c108831f06320a4c10181fb06120bfc0ef81d5039607040db82e105b20a0c16784cd098e09fc21b84c30b9e17dc09181270239185e00a8007002600441a08353090a005c09f8141047e051413e82cb059206540d282d1031a0b6413f8185057e0b8c21b817d04f20a0c15c8435093a09dc25485b1016a037406280ed0156035430685370be11876000800b00120054001800f000e004c00883c106820d4c2428017027e05041398041047e051411e861502ae0aa40b2853f08f20a6413e8335043e0c9c108831f06320a4c10184cf03f60c44184828f03d2128424d81e104ea075c15881cd02e6070c0bd81b903060b6c0c581a703260b2c1648195034a0b440c682d904fe06141718437098605f414182b9099a131c13b85b10bee03c4088810c8c370004005800700260f042428487091209cc30a815705520594112821f0c3609ac0a4861d052a0c9c108861705220c6410186210346188c0da81bf0392074c0ee81e5060a18941838311051e128c250828104ea1864158819302e6062c0c1817a8c4b00040058009002a000c007800700260ef41df83c1079a121413981e705fa077c14581d50a7e11d4239847903960a64138826d04fa0704199829d036e08740a881af064a0a940d3820f02b20b2c18b82ab032a08040b3818d061e0614147817d094205d415982748c47000400583bd077e0f0413981ad05ae0694140819d087e1104221819504da09c413a818d053a06140a8817d054a05d40ac82b302ce0aaa310c0010016000c00783bd077e09cc30a8157055205940b5817102f206040c4819103360b1c0c9827d0316108c210818304e209b40bd829d02e605440b682a502ce0aac0ac461780120054003801304e618540ab82a902ca05ac0b88179030206240c8851b095a185c13e828103ba0b1c0e981a303920b5c0df81b48c3f001c0098485090e07e41888201051e0c5c25782908c3b002400a8003001e001c00983cd090a121c139861502ae0aa40b2816b02e205e40c081890322150c293852509a6135426b8299051609f4140828f05220ccc163821d0346085c16b8211036a0c640df820303920c440e9830705fa077230dc0010016002400a8003001e001c00983c1079a1214243848904e618540ab82a902ca0f7c21e827505020ac40b9817b0306062c0c9819b03460b5c0da81bf0392074c0ee86170522186414a85430a4e135414c828b051e0ccc17e821d060e085c18882110632080a30cc009002a000c00783cd064e084418c820303f60c2430c828b0a7e11e414c827d06660b2410e81a5064a0b6410781b7062e070410081cb03f2075418381e703bd1866004801505fa0bfc18381df03f2075410081cb062e070410781b7064a0b6410e81a506660b2414c853d04f9185e00480150006003c0038013079a121424485410a3a135c257829905160a54147833305fa087418383250622083c10482028c2b000400583bd077e054c0a88615029209ac1e183c504da09c40a582a3029d1856000800b077a0efc0a6829d029e09b415183c704e1184e0038013090e1224105831b04220a4419384d70529) (q (ReplayFast.packedGroup 6 0x54003801307821214139861502ae0aa40b2863307420e7c1468623036a06fc0e481d303ba18b4183862b0502154c13e82cb032a06340c2817d0c3a0a4c1908319040607ec1888309051e0bfc25081df04ea075415881cb02e607040bd81b703060b640c581a50592064a30ec0010016001c009801107820d042428017027e0504139823f028a18540ab82a902ca18cc1d0839f051a133c31481c1039607540ef82ff06120c4c14784a1093609d41588173057205ec13b82bf083a132c25f82790b62152c07885fb02220432314c621034618cc1d0839d0c560a040db86288c5700040058009002a000c007800700260ef41df83cd090a121c2448041047a089c11086330a160e7c1468623036a06fc0e481d303ba18b418384a3095a134c21f8441051e0a4414a826d04e20c44194862b0406084c0ba8319063605f41088205030a0c9c189818d043e0c240ca822506720a6c2aa8553051609f417f82cb03be069c0ea81af039607040db46238002002c31081a305ae188c1408149087a09aa30fc0010016001c009801107820d041a98485002e04fc0a08273047e051430a81570552059431983a10622187c147831f0972128c250849b05260a0413a82db0562069c0b982cb02f606540c1818d0316061415f819302fa09e416482b90982069413b82d9083a132c17185b1050603c42638111021a17da319c0010016002400a8003001e001c00983bd077e0f3424284870912010431081a30c660a0425184ad09a610f421f8441051e0a4414a826b04da09c40a4862b0c4605d40da817d037e06140e4818d03a606540ee862d03de0c3c1008317041e0c9410e861d051614fc2aa82990c4e0ccc19c829a8c3b002400a8041047a187419c86350c320c44146820307620c6414d82110ac20c9c14c8335043d18d6004801503e20c1c17f828d03be0ec40ea829b0396154c0e0827d036e0b2c0d781a68c3b002400a82250666087c14c83270a7a084413e83190596080c0d38311035e07c40db82ff0382077c0ea81ca8c4f0ecc1d883af051a189c18346338002002c00480150006003c003801307820f342428487091209cc020823d0c2a055c15481650c42068c16b81b5037e07240e981dd0c5a07bc0fb81ff0c6609f430e82950a86156c29384d109aa135c14c828b04ea0a3c14883350562087c0b9821902f6084c0c1831b031608140c983130592069416c81b70382072c0ea81df05fe07c41848311051a080c1d883190536084419c82170666087230ec009002a000c0078007002600441e684870082187414c85610a86150429f853305220a2c31a820304120c641088327043e089419c829b07660ec41d7828d0c4a0c1a31ac0070026121402081fb03e60c040f081d7039a070c0dc82db034e18d4146861b060e0ce4188829b051e0ebc30b4635800e004c242804107620e4c14d8339044a087c19382110c2e0a3c18786350401185e000800b000e004c00883c1027e050413981450c2a055c15481650942126c13a82b102e605ec0c186170326062a30ec0010016002400a8003001e001c00983c1079a12142438273008208f430a81570552059419a821f064e084430e828f061e0804318828b0c6a0a442ab84ab0c5e09d414682b1076205cc14d817b0672060c199818b043a064c19282c9041e069410482d9040606dc18881c103e2072c17f81df03a918d6008862103460c6418b8203063e0c440f8830705fe0a340ef83950726075414981cb099e07040db86288c63002400a80070026121c2aa851d05220c6410186308c3b00040058009002a000c0078007002600441e0834106a60f342438017027e05041398041047e051430a81570552059425c84af0942126c1488275062a0c64158820302e607ec0bd81f30306062c0c982c9034a0b640db81c1039607540ef861d051a0ec41ca83930c6a187c0f881e905fe078414581d70aaa073414d81c3067206e4171833305b60a0c10e81a705a20c94165827f063a065421b8293031a131c26684c3030a17dc0be810d0572044413b80f10b6118d600480150006003c0088353079a04fc0a08041028a083c18f832505260874199833905361554145830103c2075c0e681c303720b8c16d8283034e0b4426384cd059609fc0ca84370872130c0c685f7057e047413c81270a8e048c2e7461d80120054001800f079a010430d830706120ce430f82ff0516155414d83b3075e1872319c009002a000c0078007002600441e68485090e1224020823d0a1e144429e85530a4a146c23c8299052a0a441458335062a087c19382110632080c318828f097218cc146861b060e0ce430f829b07660ebc30e463380220d4c09f81410082051431083b1072a0e4c14d833906660874192820f063a187c14981f105fe077c0ea81cb038206dc17082d905060b3c26384cd04fe10dc26185cf0bee048c093811c8c630104188830f060e080414683170762083c14d832506720ccc10e46218002002c1e082730c2a055c1548165033618840c98149031609ac0c183df02f609d40b982b08c5f00040058009002a000c007800700260f041e68485091209cc020823d044e088430a8157055205942a0851d0a36135c25684ab095e0a64145827d052a0a0413a828f066a0ca4158821f042605cc309817b040a060c189818b0612) (ReplayFast.packedGroup 4 0x2400a8003001e001c00983cd090a121c2448041047a089c11086330a160e841cf828d0c4606d40df81c903a6077431683070c420a4429085570a3a146c26b84af05360a2c13e8295051e0ce41948311044a084c101821f0c2608241938205063e0c4c14983090c520bfc0e081df03aa072a310c009002a000c007800700260f3424480410c66142c1cf828d0c4606d40df81c903a60774316830703f2080418b862105161554293847905360a5413e8339044a087c19382110632080c0fd830903d207840eb81cd038606e430f46218012005400380130022121424480410c66142c1d0839f051a188c0da81bf0392074c0ee862d060e188414a855b0a4a135414d827d051e0ce418882250406087c18c82190642084c149831b099e18a410281c10626072c18481d505fe077a310c009002a003c003801300220d4c242813f028201040a2823d044e088431086330a160e841cf839d051a188c0da81bf0392074c0ee862d060e18ac140832904260c6c10281fd06160c040f081d7039a070c0dc82db034e185414d8339044a087c1938211063e0c641498203099e07ec188861f06120a3c13e82ff0a1e14440ef81d5039607040db82e105b20a0c16784c7099a09fc21b84c30b9e17dc091812702391856000800b0012)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x10000000100002000000000001200000202000080000000040400400090020260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002000000000001200000202000080000000040400400090020260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183cb001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0xa0000000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xc940e5820f03aa08240ef820305fe0c440f8462b8006003c003801300220d4c1e68485090e12242128477027e05041458143028a0a4431183190972128c101828103f60b640f981b7060207040f081cb03ae07540e682e903be070c17f82e303e20c2414181f9051a1274100839506c60c5c18f8293099a131c31586110c26039c31680ed09c203542f84613800a00442fb85fd07f215343098357050918b60058003001e0d4c1ec83d7002e04fc0a0800d047e051420680bf021a0314088808d01de03d42c6859d088e1752315c00700260044242844f027e05040a2840d085214c429b85a90be2041408880fa8c4f002400a8041047a089419a83390532158414d4625800e004c24384a10956188c14846198002000c002833b027e009c0a082530286051c1a18391049e0d1c1a4834d0ada159c1a284490ac5185e000800b000e004c0028011077a0f0424383ef0ac9188e001800f000e004c0088341079a12142128477027e050413e828b0082051411e861d051e188c14c8335043e0c9c108831904060c440f882ff03be07540e581c1036e06bc0d382cb032a06340c2817d0c2e104413b82b7057205ec30d81830502062c16c8193034a0b2230bc0010016000c007801106820f6c1ec8425002e007409f814104fa08fc0a2840d0852185c140843d0c3605cc15c817b04ee060c15f841d031609e40c98405059206941688619051a0e4c13f85cb0176042c0628111012203bc078859d0b4616b423782450832166a30bc00b0006003c009801106820f342128477002e04fc0a0827d051608fc0a284290c3a05c40bc81810312064416381a305ae0b640da81a5059e06fc16481c90326074c0c581dd03060af417e817b04f20c1c15b828d04ee0e4c20e84050c4209fc24685cb0b5a042c08880f08c4700040058009002a000c00780070026001400883bf07820cf41e683db0912129422783d9084a11dc00b801d027e008c019814104fa0a2c020823f028605141a1840d0852187429885610a6616a414d80b1018e04840978339018a03b4093813d044a024405280db01ba039408d813b043e183c19384d909be13742708535042216742d1831908de091412e82030bd60c440f882ff03be07540e581c1036e06bc0d382cb032a06340c2817d0c460a042f782d907be166c12585690c2e0e441a6856a8c47002c00980110682113c00b823f0926125c30d85dd02e60ae4253817b04ee16c415f840504f118a600480150006003c003801300220d042438489084a04fc0a0827d0082051411e8429044e08842a883b307620ebc146861f0c4218a40d782d90c32069c1408203059612b4269861b032a0a4414a8173031a0c64194817b030a0c840c182bf02fa0a4c0c582790572064c26082770592104420e82d104fe10bc31185ca8c53000c0078007002600441a983cd090a121c2448477027e05041458041028a08f42148227044206dc0e081cb03aa077c17f830903f6080c3148291063218943138211052a11ec1938329043e084c190833506360a4c14c8205099e07f4189830b051e0c0424d853703c2183c0eb810f039a04440e180fb05c60a0c266849d0be118a60048015000e004c2428489008208f411382210a82135c2578299052a0a3c19a83290626087c10986150409189e003801300221214244844f027e05040208145047a1034214822704420c641088625052a0ca419382130642087c18d8293066a08142678299062614c414785a90a6e04bc307813d027518960048015000e004c2428041047a150c26a8299051e0cd4189821f040a0864109831a8c470054001800f00260044227842508ee04fc0a08253028a051c20684290176038406280ed0156031c06480cb0b5212dc29885b70a3e183429585290b8518860058003001e00441a083d907ae109400b813f0282003413e823f028a1034214861d02e205e40c0818903220b1c0d282cf059209fc0c9842f086e062c0c182bd02f609e40b982b7086a186c13b85cb082202ec08580c50222023407780f10b1a16741f385ac8c3f00040058003001e001c0098011079a12142438489089e109423b813f028209f41458041028a08f42148227044218740b88179030206240c882c70346122c24784a109561344221828f05220a54140832905ae084c0da831b037e08140e4831303a60c240ee82ff05fa077c18381d50622072c10181c1063206dc19082d905260b3c267827f085e10dc26185cb0b6e038407680c88c3b00040058003001e0ef41df83c107b20f5c13682710296053c151815702ba058c0b582af02ca09d40af83df02b209ac152814902a20a7230bc003001e109413e817102f206040c481910c2e0b1a30dc0010016000c00783bd077e0f041ec83d704da09c421e844304d609d40a482b1053a05940a8815f02b20a9230cc003001e001c00983cd090a11dc14581ad05b206d414081bf0946072414781d30622077418382fc8c2f000c00780110682109400b813f028209f411f81450852069416782c904fe064c161842f086e062c13d8183057a05ec13c82b7086a09dc2e584110832042c2d6811101e118560038013090e1224105831b04220a4419384d70529184e00080090006003c003801306760f342438489027e050412981470b0a012402e804b00b6158c1b383810b0d) (ReplayFast.packedGroup 5 0x128c14082d9036e0b8c0e08283039612740ea81df05fe0c240fd820306321874190827f052610bc21b84c3098e133431685f68c33002400a8003001e001c009801106a60f342438489084a11dc09f814104fa0a2c0208145085218a428583a1073e0e74146861f0c4206b40da81bf0392074c0ee82fd060e185c30c82950c2a0814313829106220c4c101830906320bfc108832103be0c9c14981d5043e133c0e5822503820ce40db82e1053606bc16c86230506069c140827f098e0b2c30d842f086e130c2e5819502e6048c0c6817b024e0afc08e82790a9617e2313c003001e001c00983cd090a11dc145862907420e7c1ce828d0c3e188430a8205095a12bc140828f05b20c4c0db830903820bfc0e581df03a918560048015000e004c24380410c52142c30b821306361854148821f0aae089419c829a8c33000c007800700260f34242848708ee0a2c31483a1073e0e74146861f0c42185c10984d309aa135c140828f05220b6418d81b7040a070418981cb0612075417f81de8c2f002400a800700261224020823d044e0884314850b04320ca410f8295044a156c19c829a8c3b000c0078007002600441a08353079a121c244842508ee005c09f814104fa0a2c020823f028a08f411382210c3a05c40bc862907420e7c14684b9095e1354251849b05220a54140831906520c841098293063608140fe830b060207840eb81cd038606e417182db05060b4426384cd0592064c0c58183057a05ec13c82b7098209dc2fb841d0b62043408880f08c530024001800f000e004c008834106a60f3424284870912109423b8017027e050413e828b047e051430e817102f206040c48191058e18a42c2804900f201fc02e807b0102012c026804f00a201bc03e86170c32189c10f862b052a1894193842f042209fc167861305220c6410181fb03e60c040f081d7039a070c0dc8623036e0b8c0e08283039607540ef82ff03e20c240fc8311051a08041478395062e12e4251849b063e0a0414982db098e133416882c90326062c0c182bd02f609e415b84c104ee17dc20e85b1021a044407846238006003c212827d035e0b6416882810592186c0c981730316060c0bd462b80120054001800f000e004c1e68485090e11dc14580410a86156c26984d109aa135c14c829b05021884147829106720b6419981b7043a070410b81cb0422075418c81df04060bfc18881f08c4b001c0098011090e122409f8141028a0a5431283270c42084430982910c56126c311461380120054001800f000e004c1e6848508ee0a2c02085410aae12b4257829905360a04147833905b20ccc0db821d0382)) (q (ReplayFast.packedGroup 1 0x441a983cd090a121c23b813f02820a2c0a2862907420e7c1ce828d0c3e188430b8615040a07f4185830103c2075c0e681c30c4e0a4430c828f0972) (ReplayFast.packedGroup 0 0xc00780070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x10100000100002000000000002201000202000080000000040400400091020260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10100000100002000000000002201000202000080000000040400400091020260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183cb001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0xa0000000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xb640db81c1039607540ef82ff03e2188428384b90942126c13a82af02e205e430d828305ca0b8c16d81c305a2073416481d7032607840c5830103060af40f9830b02f609e4317828d056e0c841b382770ac6101427d85b106f60374078829301da044406a810d0be2115c2fb461b89e6186a310c0010016000c007800700260014008833b06a60f6c24284a5027e05041298145028e0a3c1888313040607cc184831906020a3419081e106ce075c2b181cd07f20dec0e1829305c6133c1418501098e17dc05f80e7018a03b404980a50192169c2f7844f0852122c24785b68c2b002400a85410aae0a64285829a8c63002400a85430ab60a64285829a8c4f0004005800700260014008833b06a612142438489027e05041298041028e08f41138221092a128c25684d3087a0a3c148829504d60ca40a48213053a0c6c0a88205054a0c4c0ac81f302be0c040b281e10c4e18940eb81f106120734188828d0386080c1b382e30632158c141832107f20dec14984cf0c61188e00480150a7e155414c850b0535184e00480150a7a154c14c850b053518c61a98017047e13cc28084c70bb617dc07a8111021918a6000800b078209fc30c815702ba058c10c82130c2e08140fe81f50c52078c0ec81cf038a18c4140843d0886184c135827503e20524157829d02e205440bc82a5030205640c4815f0322059430e8627059d18c6000800b00120054001800f000e004c00883c106820d4c1e68485002e04fc0a0827f047e0514278861902ae05740b186310a5614b4293852509a21354145827d04ea0a3c157831302e207cc0bc8301030207840c481d70322073416381c3059e06e416c82db05c60b4414182c909e6064c3118609031604940c182bd024e05ec13c8115056e09dc20284f907ea16ca318c0010016002400a8003001e001c009801107820d041a983cb079a122400b813f028209fc11f814509e218640ab815d02c60a5419382110c5e07cc31885210a3a146c255851f051609f413a8301055e07840b881d702f207340c081c3031206e40c882db058e0b4416782c905b2064c171818b0506060c15e817b04f205cc15b82b104ee0594208840509f20aa42d8827301ba113c21480ed019216da318c0010016000c007800700260f041a983cd090a121c13f82910632080c318816502d605c40bc81810312064430a82750c3a0b3c16c81b70382072c0ea81df0c4207c4188828f0c3e13cc14182e505b60b44315862d051518c6000800b0006003c003801300220f041a0835307960f342528017027e050413f823f028a13c430c815702ba058c0af82a902b209cc152842508ee054413e828b053a0c040a481e104d6075c1ef843d039a09d40e182af037205c416d817905a206041648189032606440c582c703060af4167817b04f20b6415b82e304ee0a0c208840507ea13cc2d6861f016a17bc06280a48c5f001c0098485090e07ec1898203051e0c6425782908c5b00040058009002a001c00983c1090e09fc0b5817102f206040c481910c2a09d430e82b1059e05cc16c817b05c6060c0e1818b039a064c0eb82c903c209f4180851b03e60a440fd831904051856000800b000e004c242848704fe128425583df051e0a4413583190292080c14e831102a207c415281590c2a189c167462b8002002c001800f07820f2c30c815708ee11e4139827d05520b240b281930316060c0bd817302da0ac40b3827505560f7c0ac826b054a05240a8829c8c53002400a8003001e001c00983cd090e12240f5830303e60a2c0fd85270a3a080c14a8291064e084418c461f8002002c00380130782128430f82748c4f00040058003001e0f041e583cd04fe07a40f081d7039a070c0dc81b105a6189c13e8479084a0a2c13982ff0556077c0b381d5039607040db81af05b20b44140819d0886065413a818d056606140be81748c4f00040058003001e0f041e583cd04fe0b2c0ca818d030a05f40ba8625036e07040e581d503be0bfc145847704e60aac0b3816d056605cc13a817b0886060c140818b05b6064c16882c88c4b000400583c104fe06bc16c82d105020b24221819304ea062c158818302f605ca311c00b002a001c009813f028200340a284f10a5614b426984d10c12163406080c501191886001800f07960f3413f861902ae07a417f81e10516075c23b8479039a09cc13e81c3055206e40b282db05620b440b982c902f6064c0c581828c3f000c0078007002600441a983cb079a121c244813f028209fc0a2861902ae141c25c84af09aa126c30d8291052a0a0c19382e30422070c18c81cd0406075c0fd81e103e60c040f5828b03c611dc23c81d904e609f40e782a9038a059417282b105b605cc168817b0592060c0c9818a8c3b000c00783cb0c32055c0cd82c7032609f40c58425030609cc0bd82a902e60ac40b2461b800e004c242813f0282051427884fd093a18142f880eb01da035230cc00100160ef41df815302a218640a4826b07860f14136827102960a8c0a746198002002c1de83bf029a0a740a7826d05460f1c1384617800e004c243848904160c6c1088291064e135c14a46158006003c1e5819b058e064c13e818b084a060c139817b055605cc0b681668c27001c0098485090e122425184ad09a60a3c148829506220c9c10182110631) (ReplayFast.packedGroup 5 0x6e4171822903620a0c11582d309e618ac245848d091e110c1ef83e107c60a04310826b04da09c416d834504820524168829d059205440c982a5031605640c1815f02f605940b9816b02da05c415b816702f209dc15582bd09f209cc13c85af081a101405a8115018a049c04b809d023e04942dc85a10c0e157427585c88c47184c13e462b8002002c001800f07820f3430c815702ba058c3098629051609d415781710c5605e2314c0010016000c00783bd077e010411e847508e609c41368629043e089419a83390c45184e000800b0006003c1de83bf008208f4211842104e209b4314821f044a0cd419c86128c570d4c13e82cb032a06340c2817d02ea0acc0b38625036e0b8c0e0828309e618aa312c00100160ef41df82d90c4a0a040b2843d087e11040af826b04da09c40ac8149054a054414e462b8002002c00a8003001e001c00983bd077e0d041a983cb07b6122400b8019027e050413f823f028a13c430e829503960ba40ea81df05fe07c41848311051a080c1b1831904220c9c10f8225045208ac315818b03260b2416882db0502124c24a8497087a10fc220826b04da09c40a4861f053a0d5c1ae824102a20a14152846102b2174c0af82ab017a04640b28273018a049c158840d013e028c08f8125057217842ef85a104ee15642f684f909de181a315c0010016000c0078007002600441de83bf06820d4c1e584a5002e04fc0a0823f028a13c430c81570c6218740c182bd02f609e40b982b7056209dc0b28411080a13e415485b104e602d409983d907ae031409e827104da189c052813106ae17bc142849308c2176230ec0010016002400a8003001e001c009801107820d041a983cd090a121c00b813f028209fc11f814509e218640ab815d02c618c4109852b0a5a149c29284d309a2135426b828b04fa0a0413a828f05220abc18d8171040a05e4189818103e60624180819103c218740eb82cf039a0b640e181b905c60b6c14182d109e60b243048193024a062c0938183057a04540bd8279056e09dc208840509f216c2318c00700261224020823d044e088410c8329043e0a541128335067218c230fc0010016000c007800700260efc1e083cd090e122413f8041047a089c110861902ae05740b182710c52087c112833504520ce4115861304fa188c1458631052a0ca4109861505220c6c10281fd03ea0c0c0f181d9039e071431382cf058e06440c4818102f205c40b582af02ca09d40af83df02b209ac152814902a20a72313c0010016001c009800500220f0419d834106a6121400b813f0282094c13f823f028a051c278861902ae05740b186270502)) (q (ReplayFast.packedGroup 4 0xa2c3118625036e07040e581d503be0bfc0f8861d0a4212b425584af0a3e0a0413a828f055e05c40bc8613038607340eb81e1060207cc18982050c2e087c112833506721852309c003001e00441a083530796005c09f814104fe08fc0a284f10c32055c31181b905c60b6c14182d10592064c0c58183057a05ec13c8173056e0ac413b81650822101427c82a90b6209cc06e844f085203b406485b68c3b00040058003001e001c0098011077a0efc1e0834106a60f2c1e68485090e122400b813f00660504129827f047e05140a384f10c32055c0ae81630c62084c30e82950c2618a4145862305220c6c10281fd03ea0c0c0f181d9039e071431585070972128c250849b0c360a0413a8283055e0b94171817105b6070c0bc82d1039a0b240eb82f3032607840c5830103060af40f9830b02f609e4317828d02e60adc108836306ce0ac413b832702ca13ec202821f055216c4112827301ba045411483d907ae03b4093822b047209c413680d5024a189c2f8860506ba127c12e828706da1602315c00100160054001800f000e004c00883bd077e0d041a983cb079a0f6c2428489002e006409f814104fe08fc0a284f10c62187414a86130c520a2c311828f06260c440f9830904060c04146831903c20d8c10881d7064e073410f81c3044a) (ReplayFast.packedGroup 2 0x800b077a0efc1e0827f0c32055c0ae81630c4618c416782c7032206240c0817902e205ac157816504ea057c1ef83e107c60564135826d04e20a940a48151053918c6000800b002a000c007800700260f041e68485008208f430c815702ba058c31882130c52)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x10200000100002001000000000201000001000080000000050400400081020260 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10200000100002001000000000201000001000080000000050400400081020260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6b4170828309e613e42d885d7026604f4098462d8002002c001800f000e004c1de83bf07820f2c244862d09a610fc2208443052a09b413882750c460a740ef815103aa0a940e581590382057c0db816505b20ac40d28173033a05ec0ca8183031a062c0c2819302fa0b240ba827d056610940b382ab04e518b6000800b00120054001800f000e004c1e0835307960f3409f8141001a0514278861502ae18b4295852d0a4e1494268828b04fa09d417f862903be0a0c0ea84f3039618240e080c101fe04e40db80c5022204f416c808d020e04b40d2861905920f540c9858d03160f5c0c1827302f60aa40b982b102c918b60058009002a000c007800700261224252800d052a188c0ef81d5039607040db82d9034a06740ca818d030a05f4316862504fa146c21184210bde163409a813d025118b6000800b002a000c007801300220ef41df834107960f6c00b8019027e050411f814509e2122c246848f07c20f8c1368271053a054415281590c5a09f4288842504e60aac0b3816d02e60ae40bd8277057e09e420285ad016a031404780970b7e16e412084bb0b1d18b6001800f00220d041a983cb002e04fc0a08253047e05140a384f1058e0b240d1819305ae062c17081830c660a0c0bd84f302e60adc0b6827702ce13e42d682ab01ba04cc13980ed027a113c21480c9026216dc25a84b30bb1188e00480150006003c1e68041047a079c17f81ef0516188c29f855504060c641088327043e089419a83390532142c14d46258002002c001800f07820f3413a862505160bfc0ef81d5039607040db82d9034a0b243168193031618ca312c00b00120054001800f000e004c252800d0a3a11d423985ef0b1a04d409e81288c6300040058009002a000c007800700260f041a983cd094a00f430a815702ba058c1e183c507be10f413a8281055e05c40bc818103120644314828309e618bc318827d0c4a18cc0c581930592069416c81b70382072c0ea81df05fe0a2c2aa85270a3a185c2f78267014a034c06280ed0c5603a420b84650bfd18ce008834103060af40bd8279056e101413b462580120054001800f00260f3431286330c2e148c28e861f0516070417f81cb03be0752319c009002a000c007801300220d041e683db027e05040a284f10a56149c29486090516030407582ff018a03b40ef8093019607542d381cb085210340e085c3036e104416c8277034a0adc164817b0326062c0c146178006003c003801306820f341ed8347094a005c09f8141047e050c0a284f10c2e17bc05280c501660304303860909f2136c13b85a3056e16ac0bd847703060a2c0c582ff0326077c16481d5034a072c16c81c1036d189600a80070026129401e82670a5a18942af85230bde029406980c501da18ac074841708ca17fa318c009002a000c007800700260f6c1a384a5002e04fc01e8141047e050c0a284f10aa6149428d84250bde029406980c501da02bc05980c10c5603a42d5841708ca168c26d860904ce17fa317c011027e05040a285070972126c31746298006003c1e583cd0c2a055c314827d08f21094145827305fe0aa40ef816503aa0ac40e58173038205ec170818305ae062c0d1819b032518a6163862905ae068a317c0070026121409f8141028a13c4279849d09fa17c430280d501da03aa312c009002a000c007800700260d4c1e684a50c2a055c30f81c1039607540ef82ff0516155428e84790bde09f405280d30c4a0314076828301d213cc315841708ca17fa30fc00b00120054001800f000e004c00883410796129400b813f028208fc0a284f10c2a055c0db82d9034a06740ca818d030a05f4316827d0a22146c212850d0bde09cc05280d3055203140768165016a037c158861f05720f9413b84110b5918b600a8003001e001c009801106820d4c1e584a5002e04fc0a0823f028a13c430a8157058e0b240d1819305ae062c1708183050605ec0b982b7056209dc0b2841109f20aa42d88273016a03742278429018a03b405280c90bde148428f85b68c5702bc05986188c5318540ab82e10c4a07040ef81d50395189e00480150006003c1e6804103e60c24180828d05160ea41cb853f0aaa0a6414d83390665186e0048015000e004c2448041047a089c11082190652087c14a8225066a150c2ad83390532142c14d46158002002c1df8615029e0a8c30d827102920f1413546258006003c1e583cd03d20bfc0f0828b03ae11dc0e6827303860aa4171816505b20ac40d28173059205ec0c9818b0305188e00480150006003c1e68041061e0c4410081f1060e0c5c17f828d041e0a2c1d48397064a14fc2aa829b0532087419c83328c43002400a80070026121402085410aae12bc147831306220c24101828d04120ea41cb820f05360a6419283390666087230fc011068205cc15c817b04ee0afc13c84050b791876000800b077a0efc1e0816b055e059413a815f07c20f8c0ac826d04e20a7415281508c37000400583bd077e18540a7815305460544138829d078e09b230cc003001e0f6c1a38017027e050411f814509e216842d2840d0b55185e0038013094a04fc0a0814509e202bc09680c5027a029409c85ef0c0e139430446158002002c1de814d0296052413683c304d5184e0038013090e1224105831b04220a4419384d70529) (ReplayFast.packedGroup 5 0x121c244861b0426187414884d7052a18a410f8613040a18840f84629801200540038013090e010411e861d052215042ab8225066a0ce414c850b053518760038013090a186c109831b040a07f40fa861d03e207e41008317041e18a414784a30c5e0a02314c009002a001c009848906260c441848203051a0c641d483970422085c10e8629043e0c9c14a85430ab618b2314c009002a010411e8225066a0ce414c8561053518be000800b0006003c003801300220f041a983cb091204fc0a081450c2a055c0ae81630a0e12e425784d50942126c317829504ea0a0c19282af043a05c40bc862904fa188c0f181d9039e071417282db034e0b2c0ca818d030a05f4319862703c2075c0e681c305c60b640d282c90326062c0c1817b02e6185c15883d902ca0aa4139462780120054001800f06820f2c1e68017027e0504020823f028a08f4278861502ae186c31381fb04060c641088321064e087c11283350672186414985030c5616c413b82b905620594154827308ee0a2c180830b051a0ea41cb829b0ac20a62315c0070026121409f814104a6051c06e80f101da044406a810d0be2115c2fb461780120054001800f000e004c00883410796121400b813f0282094c11f8143028a051c278861502ae05cc15b82b104ee059427d82a90b6209cc05a80dd022a10a42068477018a03b409380990156032c06a80d7024a170c2f8860b082611f42e0854f0c1a14ec307463380220d04020823d0c3618cc0c581930592069416c82e3038607340eb81e10c4e07ec101831904220c84193821f044a0cd419c8619052612fc260827704f20adc15f817a8c33002400a83ab07320a6c2b082988c47002400a8003001e0f340f5830306160a2c146853f0aaa18b2314c009002a010411e853d0aa618b4146830903f6080c18c8211064e087c112833506720a64285829a8c5b01041d4839705360a6419c83328c3b0004005800700260f041a9861502ae05740b1863104d6052430e817102f206040c481910c5a128c250862f050209d431482828c5b00040058003001e001c0098011077a0efc1e0834106a60f2c2428489002e04fc0a0823f028a13c4147862d0502124c24a84d3087e1104221829504da09c413a8623053a077c0a881d5054a072c0ac81c102be06dc0b281af0562069c0b9819f02f6065c0c1818f0316061c0c9817f0c320acc0b382ab04e6109413e82cb059206540d2818d035a061415f82e102fa09e414182b909e609dc208840509f216c42eb8133027a04c230cc01106820d4c00b813f028208fc0a284f102ea0aec0be8277030a0b04208818d04f20654202819d034a)) (q (ReplayFast.packedGroup 1 0x2400a800700260f04243861502ae05740b1861d0522146c26b84ad095612bc13e828104ea0abc0b88179030206240c8861b0c62189230dc0070026) (ReplayFast.packedGroup 0 0x10016)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x10200000100002001000000000201000201000080000000060400400081020260 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10200000100002001000000000201000201000080000000060400400081020260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x9ac13682a50292054414e46318002002c00a8003001e001c0098011079a12142438489027e05040208145047a10dc21c8227044205cc0bd81830316064c16481a50c6218a41e783e908e610fc14582810c4a070c0e681d703c20c040f981fb0c3a080c14a83290426187c10281fd06260c2c147828d0a0e12e4257849b052216dc18c80c904220c84076832701c203ac10f85cf0c121814112855d0a060ce414983ad053518a6000800b00120054001800f000e004c1de83cd090e12241368629038607340eb81e103d207c40fc82010c560a2c31683010a7a154c292851b03e618bc14a829103f6087c101832704220c62314c1b90c5206c40bf81a9030e0b340cb818e8c5b0054001800f000e004c00883db090a121c244813f028201040a2823d086e10e411382210c32169c316809303e603140fd861d0176030410182950b9e0ca4109861f040a07f4189830b051e0a3428384af0c121814148855d0a060c641088321064e0a4c10f83ad044a0ce414d462b801200540038013002212142438489027e05041298145028e14fc2aa85270a3a18bc14a8291043e0c5c193820f063e08441928319043a080c0fd83110c660c2414780eb01fe0a3428384b9093603b408880d5021a188c14985030be2115c2fb462380820eb41cd829b05320ce419946318002002c0048015001e001c009801106a6121c24484a5027e05040a28437087202d406e80f1022a04cc06280ed0222049c09e808d014a02a405580c90216047c09281310b9e144431886230a7e1554293851d0c5e0a54148821f064e084418c820303f618cc0f481e103ae07340e1862b07be10f42f782810a0e0b6430282e309fa0a0a315c26b0c560522319c0070026121409f81410082051421b81f1061207e4188828d04020a3c18b8507041e0c7c30283250a06087414983ad07360a6c14c8339066518c6000800b0006003c003801300220f342428489027e05040208145047a10e41138221079e0fa4239843f05160a0416c8631038607340eb81e1060207cc30e82950652084c30f820506260a3c25c849b0b6d18c600a801300220d041a9813f0282051421b843903720b8c16d8283034e0b2c0ca818d030a0afc0be82790572151c13b841109f216dc30285450a4214ac306462b8002002c0048015000e004c1de83bf06820d4c24284870912129400b813f007a050411f8143028a10dc30c827104da188c14e853f0aaa149c28e81510c5e0a5414882a5043e056419382ab0422059c18c82030c561284221828f05020c4416c81f103d207840eb81cd038606e417182db0506069c1658195031a061415f817d04f20ae421d827709f2181430384db04ce17fc2d084ed0bae11742ed462b8002002c003801307820d041a98485002e003411f861904ea16341598493092a128c0ba828f02fa0c440c281f1031a07a40ca81e10596075c0d381cd035e070c17181b9050606c42eb81a909f20b3413b81970576063c0c3817e8c53000400583bf0c3209c4314862b0c4a059c14082ab087a056413582a50292054414e462f80120054020823d044a0cd419c82990a160a6a316c0010016000c00783bf07820f3430c82710516188c18081e103ae07340e181b9036206a41668197031e061c0bf86290c56059c1558159054a054414e814904d60f7c21e827505020ac40b9817b030618940c581a50592064a315c00100160f040b682b302e609d40bd844303060a040c5862503260694164462980220d041a98017027e050411f8145086e05d415d817d04ee061420885b1031a13e40ca828305960b8c0d781a68c4f004409f8141028a10dc21c842f0c2a172c07781110215189631282d88c47000c00783db0c3202d408a80c5024e024c08f86150b4d1866000800b0006003c003801307820f2c1e684850912010411e82270442186c0ab83d3080e0f64211847507c61104139827d051609d414082a902ca0ac40b9817b0306062c0c982c9034a0b64310861901b6047c076812701960454311828f0c4a070c0e681d703c20c040f9861d06260a5410283290426187a312c01106820d4c00b813f028208fc0a2843703720b8c16d8283034e0b2c0ca818d030a0afc0be8279057210d413b841109f216c2311c011027e05040a284370872141c24d85c28c43001c0098353090a121c244813f006605041298041028e08f4113822104ba13dc27a84f305060b8c0e181cd03ae078418081f303f6080c30e82950652084c30f820503fa0c4c0fa830b051e0c0c14684af03c60be41b1836705220bcc1448319050e0dc4108836d064e160410f82390452089230fc009002a001c0098487008208f4105831b04220a4419385410aae087c112833506720a64285829a8c3b002400a8007002612142438041047a150c2ad84d509ae0a3c1488313040a0c6c1098219043e089419a83390532142c14d461b8002002c1de83bf02a6054430d826d02960a740a78149054609ac1e282708c37000400583bf078e0f0c138826b054605240a7814c8c33002c0078017027e050411f8145086e0f4c1ea85a08c2f0004005800700260f041a08485001a09d42c682b309460aec1478277061e13fc1008293063e0c5a30ac017027e050411f8145086e10bc20685a28c2700040058003001e001c00983bd079a121c01482510add) (q (ReplayFast.packedGroup 6 0x186415b817b057e06340ca85550aa60a2c13e8301059607840d381d705b607340e181b88c33000400583bd077e0f0430d815702ba058c30c827102d60abc0b2827502be0f7c1f0815904d609b4152814902a20a72309c0010016002400180070026001400883bd07820cec1a88487027e00ac0a082530082050c0a3823d0686189c26183f90802084419083270526087c1c08383044a0cd41148299045608b4118823304760e8c1c585670ae21594043808b0106184c12a8357070a158c2c1835f06f215ca30fc001001600441de83bf07820d0430c82710c4e10d4219827904ee18a40cb818f058205f415c843d087e110c135826d04ea0524158829d02ca05440af8159054918a600480150006003c003801300220f3424284870912010411e82270442189c261819f034e06bc0db81c1039607540ef81e703de18a414084a3095a134c1478291052a0c3c194820104260c5c30f820f040a0c94189821d0c460a2c17f81f106120c4414682030632084419083270526087c1cd83ad044a0cd419c82990ac20a6a311c009002a000c007853f0aaa11e4317827d03d20b340f081a903ae06c40e681c3037118a600480150006003c0038013079a121c2448041047a089c11082db0372070c0e681d703c207a40f881f90402187414a83290426187c102862903e60c04145851d05220c5c311820e8c53001c0098485090e07ec1898203051e0824257820f0c460a4230ec009002a000c00783cd0a4e187414581f30601188e00480150006003c1e68041047a089c1108329064a084c10e861f040a07f40fa86230c5e14fc29e828b04fa0c0c16681e30352076416e81cf038a06ea311c009002a000c00783cd0aaa154c145827d06060b340f181a903b20b740e781c5037518be0088627098618bc10f832704220c7c18c82930406188c0fd83090519185e000800b00120054001800f000e004c00883cd090a121c2448041047a089c11086270986128425584d108860a3c148829505020c3c19482db0402084c0dc83170c3e070c1078205039a0c9418981d7043a07cc0f081e9060207c4184828b06220a3429f85550406188c18c83210525189e000800b00120054001800f000e004c00883bd07960f342438489027e05040a284370872189c13e85110a7a154c292851b084211e4212850d0b9e18bc14a829104da0a2c13980bb01c2042c10f80c501da0444193808d014a032406a80f101ea03fc1088319040607ec0f9830103c2075c0e681c30c62185c31481b70c42070431981cb05fe077c0ea46178002002c003801307820d4c252813f0282051421b82750c2e17bc31285070c420b8c30284fd0505185e000800b000e004c1df834106a6121400b823f0c3209c42498495094610f4147826b062205240f8829d05fe05440ef82a503aa05640e582ab0382059c0db82b3035e069c0cf8197031e061c0bf861705760a0c13b84f309f2175a318c16d02ce18c230bc00100160efc30c827102e605ec0c1818b0326066c0d181ab05be06fc0e481d303ba0bf40f786290c4a10f413586170292059c14e82ab02a205641524625800e004c0088341090a129409f814104a605140a38439050217bc16c85070972126c0d285b7033a11440ca85f1031a13ec0c2827702fa0ae2314c0010016004c1a08017027e050411f8145086e122c24684430b5a0a0413b82d9057206940be819d030a06540c646178002002c003801300220f041a08485002e04fc0a0800d047e051421b861904ea163415984a305760a3c13b830f062210442d88201060e185c18b828d0c46083c10e83248c4f00040058003001e00441de834106a60f2c1ed8017003a04fc0198141047e051421b84390c32189c12e84f709ea13cc141862902e605ec0c1818b03260b240d2862504da18b40d782d90c56069c1408273059610f4217840d032a172c0c680bb0216061415f80c5022205f413c809101de03c415c859d04ee09142cd8411083216b2316c009002a000c007800700260f342438489027e050412981470c420b8c14581c30a7e1554293851d039a18bc14a829103ae087c0f0832703d208440f8831903f2080c10081fb062e07cc184820f03d60a3419281e305f20d8c1b3821d05e60a24111828706e20db42c0823904520cdc199829b0a160a62315c00100160efc1e0861904e206bc16c81a705020b2c21e8443032a09ac13a818d0292061414e817d02a205d415282b302b2059c15546258002002c001800f079a11cc21f828b0502188416c46298002002c001800f077a0f041e5861b02ae05b40b3862904da0f5c1f0827304ea0aa415881648c5300040058003001e004c00883c107960f3400b813f0282094c11f8145028e10dc21c863104e6113c217840d08ee172c14580e1021618840768111018e032407780f10b52167425b862904ea122c24785b68c5300040058011077e0d0400b813f028208fc0a284370c36055c0ae81630c3209c415782b102ca057c0ac82a502a20a740a4826b087a0f9c14082d9034a0b240c9818b030605ec15b8277082216b2318c00100160efc1e0861b02ae186413882a9055605940ac82b1054a09d40a883df053a052413546278002002c001800f077a0efc1e083cb0c36055c30c82710c4e09cc15481650c6205b4158816704ea0aac1ef83e102b2) (ReplayFast.packedGroup 4 0x48015000e004c00883410912189c21a843304f209dc30f82810c320adc0bd82bf031a065431882950a4a187413e81e10596075c0d381cd05b6070c0dc46318006003c003801300220d041e68487008208f411382210c4e10d4219827904ee187c1408619056e05ec15f818d032a06740d282d9036e07040e581d503be18c414582ff0c360ca4309820b040a18a4148862f0632188c10181fb03e518a600480150006003c003801300220d041e684850c4e10d4219827904ee187c1408619056e05ec15f818d032a18c4145851b095e09f414782cb0626069c0f982db060206e40f081c303ae073230dc0010016002400a8003001e001400883c106820f2c1e6813f0282051421c861b02ae189c1fd8435086609e413b8629032e063c160817d0572187c1408619056e05ec15f818d032a06740d282d9036e07040e581d503be079c0f786310516188429e827d0596069c30b8275056205941548273085e103430a85310b52036c07680c68c6300040058003001e00441de83410796189c21a843304f209dc3148197031e0b040be82b908e611dc136863104e518be0f881f904020c5c107862f043a0c92311c009002a000c007801106820f343138435086609e413b861f0502)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x10200000100002002000000000201000201000080000000050400400081020260 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10200000100002002000000000201000201000080000000050400400081020260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x27049d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x2000000000000000000000000000000020000000000000000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3f04d1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x200000000000000000000000000000002000000000000000000000000000000 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x5c09f814104a608fc0a281470a7e14f429785a70126031405680c30b2e1204307462780120054001800f000e004c00883db090e12242268017007609fc020823f047a089c110862704d6052414e8151054a0564155816702da05cc0bd81830316064c0cd82cf035a06d40df81c903a60774316862f0372070c0e681d703c207a431181f1052a07e41948201042618541078613064a187c13284c5097a133c2cb80ad0256031409e8093026e17e42fb852305220c6c1028625066a0a6429f853d0b4d18960038013090a087c31283270a06084430e828e8c5f002400a8003001e001c0098011079a12142438489089a005c13f8041047e08f40d8862f05a60a3c319827d0a1e14f42a985250a3611e42868299052a0a44145833505fa087c0f78327061e08441008319062e080c107831f06220c94183821d051a0ccc19c829b075a0a4c26284bd099e165c2db80d901da0322316c009002a000c007800700260f342428487091209fc020823d044e0884285862b03c2075c0e681c3037206c4169862f051e18cc13e85530a4a146c23c829b052a0a44145833906520bf4112821303de087c18d830f064e0814100821106260c5c18c831f04060c4431686308c67000400583c104fe0b2416582d1032a0b6c0c68281030a110c0be827502ea0aca318c015001e0044226801704fe08fc17e82ff060e077c14681d50736072c14981c1098a12f426781b70b2e06bc06c82d101da0b24064827d0a1e14342db462f8002002c0038013078209fc25184a1050209d416d82b305a205d40ce817d032a06340c2462d8016001c0098011090a113400b800d047e07c418481f906220a34100828f0736185425184a1063e1634149808d098a12f406280ad0b2d189e000800b00120054001800f000e004c00883c1079a12142438489089a005c13f8041047e0f7c21e827505020ac40b9817b0306062c0c9819b059e0b640db81c1039607540ef86270a1618ac0f081d7039a070c0dc82db05a20674164819504fa063428785530a4a146c23c850d057e0a6c14a8291051609e419c82ff080608940f8821f03f20c9c10082110c2a0c6418f820303f60c44184828f051a12e41cd85b70526032426280ed01b2165a315c009002a001c0098487091201040f481f103f2080430a820f0c560a542ad84d70c360a6c148820506720c6c1128213043e0862315c009002a000c007800700260f342428487008208f4113822106520c94109862b0522155c28e84af05360a2c1478339060208940f9821f06260c9c1028211041518ae00480150006003c00883cd07b6113400b8041047e0c6c10281fd0c52089419c829b0aaa154c14585a70602024c0f9830b018a07ec14680ad04060e6c18c83210526131425e85968c53001c0098011090a113400b823f043e0cb41938211063e187418c828f040612e40fd8309051a0e7c1cd82970526131425e85030b2e17dc095813d026d189e13f86210c4e18a413e82c905a20b6c0dc81c3039a075c0f081e903e207e43098201041e1852314c009002a000c007800700260f3424480410a7a154c292847905320a6c14a828b06720bfc19981f1043a07e41928201041e1852313c009002a000c0078007002600441e68485090e1224226801704fe010411f823d0c4e07840eb81cd038606e416d82d1059209f4287853d0a4a146c23c850d05320a54148828b066a0bfc10f81f1064e07e4108820106321854101831f03f60c44184828f051a12e41d685b70526032426280ed01b2165a313c009002a000c0078007002600441ed84870912129422680170076010411f823d03d207c40fc82010c2a083c3118295064a187c13284c5099e165c056812b018a04f404980a5026e17dc2fc8523052217bc2818625066a0a6429f853d0b4d189610f832d064e0a5c10883b106320a3410181fb0611188e0048015000e004c2438041047a150c26b861b05320a4410283350636087c10c82128c43002400a800700260044243848904fe010411e84bd080609e415f818d032a067416882db0372070c0e681d703c207a40f881f90402185410786130c3e0a542a184d70c360a641488205066a0c6c10f82190425187e0048015000e004c2428487008208f411382210652084c30f81fb040618841488541095e0a6414783350626087c10283270422082a310c009002a000c00783cd008208f418d8319040a084419081fd064e0a4c10f83ad066a0a3414c830b0a7e0c04145461f80120054001800f079a010411e81f306120c04146828b075a14fc1498299063e0cd410f83268c27002400a8003001e001c00983cd090a121c24480410c26087c30b82110416081430d8295064a087430e828f095e0a4418c820303f607cc180828b0a7e155414c829b06720cca30ec009002a000c007800700260f3424383110626080c0f9831906020a4428e828a8c37002400a8003001e001c00983cd090a149c26a828b051e0c0418981f28c33000400583bd077e054c0a88619029209ac1e183c504da09c40a582a3029d1866000800b077a0efc0a6829d029e09b415183c704e1185e0048015000e004c2448041042e0c9c10e82950a86156c14c829b06720cca30ac007002612142438209062e080c1488311095e0a3a309c009002a010411e8225066a0ce414c85610535) (ReplayFast.packedGroup 6 0x186c0dc81e10386075c0e646338002002c001800f000e004c00883bd077e0f2c1e68485090e113400b813f006a0504129800d04fe010411f8145028e08f431c827d0c4e07c4214840d07ba0f641eb847704e209b4145863302e205e40c0818903220b1c16786370c3a188c14c81e1066a075c10f81cd0432070c10981b90c760a0416d82d905a206dc17182c90382064c0e5818b05e2060c15e817b04f205cc15b84030b2602b406c8101025603140768111027a023404c80c70192032c07781370b52097c25b8481090618b4143858d0c56135426b828f05220c4418d8203040a0c64189821106420c2410b8617051a0cb41d883ad052e0a4c2fb850109fe0a0c1aa82768c57001c00980110912005c09f8141047e050c0a2863904fa189c0f881f9040218541078295064a08741968333045208d431584d908120e2414b84f10b3a168c20b84f30b820a0c2e18355082209da31dc0070026121424384890c4e07c425184ad09a60a3c148829506220c9c10182110631189e000800b0006003c1de83bf07820f3413f863904fa07a40f081d7039a070c0dc8627050210f421f8441088609ac136827104ea052431a829d08ee054414582a505fe05640ef815f03aa05940e582b1038205cc0db817b035e060c168818b0592064a313c0010016000c00783bd077e0f3413f863904fa0b6c16882c90326062c0c1817b02e618641ec83d708ee09c4136828b0c660bfc0b881df02f207540c081cb031207040c881b7058e0b6416746198002002c001800f00260ef41df83c1079618640ab827305520594158827509160f841f1826d0c4e09c231cc0010016000c00783bd077e108c210842504e218d4136461d827e05040a2840d07ba000c00780110796113400b813f0066050411f8143028a14cc29885a9018e04bc076813d01b2036c072813b0b2a183c22d853909c214d42ce85a304ba11bc2f546238006003c003801300220f2c244844d002e010411f823d03d20c0431181f103e60a540fc81fb0402080c30a861d041e084430983270c3e087c26284bd066a165c14c80d90a6203b406385a88c6f002400a80070026004424284870912113400b8041047e08f411382210a160e9c1d1863703d20c040f881f303f6080c30d82950652084c30e821106420c9c10f832f044a0ce414d855705220c6c10281fd06260c2c147828d09720e7c1cd82970526140c26284bd0b2e17dc095813d026d18760038013090a121c1058319040a0a4430e84af051d186e0048015000e004c24380410ab6135c30d829b0522081419c831b044a084c10f82188c6f00040058009002a000c0078007002600441e083cb090a121c244844d002e04fc0a0825304fe08fc0a381e103ae07340e181b903620b4c1658195031a18dc0c9818b03060af40bd827902e6100c2c9862b015a03640958235018a03b409e8229014a031c0648137044a16a410f84b7090218b413a82b102ca057c0ac82a502a20a740a4826b087a0a0416c81b70382072c0ea81df05fe07c40fc82010c2a083c31c82950ab6135426b829b051e0a4419b83110446080c10e8319042e084231cc009002a001c0098487094a0c94193821d065a084418f8223066e0a6c2ad85570bde0a4418c820303f60c24146839f07360a5c14985030bed18de13f82c90c6e0b440f881af05fe06dc0ef81c103aa072a319c00100160f0430c815702ba058c0b582af02ca09d40af83df02b209ac152814902a20a72315c0010016000c007801107820cf41a883cb089a005c09f80330282094c13f823f028e18640ab815d02c6164c06c810101da044406380c901de16a425b84830c5a09d415782b102e205940bc815f030205640c482a503220544163829d059e0524135843d05020b640db81c10396075417882f7050e15ec2bc825d06b6167c23282888c5b002c0098011089a122c24785b68c6f00040058007002600441e08485090e1224226801704fe010411f823d044e088416482d1035e0b6c0db82810382128c25684d3087a110c0e5828f05220a54135827503aa18bc194814903be08441098321053a0bfc193831b02a2087c10282a5044a0c4c0ac83390612057c14d828d02ca0e6c158829302e6131425e84cf02f6165c15f812b04f204f42a581370bf118d6000800b00120054001800f000e004c002801107820f2c2428489027e050413f80410286051430c815704e60aa40b2862709360ff425884dd09160a3c13a82b102e605ec0c1818b0326066c1678635036e07040e581d503be18dc0f8862f042218b4285862b03c2075c0e681c3037206c4169863304fa154c292829b052a0ce41938225043d18b600380130912010411e862d0c620a6414a8335043e0c9a31bc003001e0f3413f81e905fe078414581d708f2073413e81c3037206c416986328c6b0004005827f035e0b641688281033a10f40ca826b031a05240c2829d02fa05440ba82a5056605640b382aa8c670004005827f059218cc168816705b60aac1408159087a0a941358151053a0522317c3110c5e080a318c009002a001c009827f0a4a134c311827d0502078416481d705a2073416d81c3037118be0048015000e004c243827f04160c6410282910c3a146c25681e104fa0a040eb82c9039a0b440e181b905b518b600480150006003c00883db089a)) (q (ReplayFast.packedGroup 4 0xec0a0827f008208fc0a2823d044e088431c827d0c4e07c40fc82010c2a083c319861902e605ec0c1818b03260b241688631052a0ca419282130c6a0a0416d81b9038607340eb81e10c5e142c310861f04ca13142678597015a036409580c501da04f405280c9026e17e42fb852305220c6c10281fd0c4a0cd414c853f0a5e0a2c31683010bde07cc185850303f60a3410183b106320a5c108832f064d18be13f863904fa189c0f881f90402185410786330c3205cc0bd81830316064c16482d10c6a0a0416d81b9038607340eb81e10c5e184a31ac00100160ef41df8633087e1104136863504e118be00480150006003c003801300220f3424284870912113400b8041047e08f411382210c4e07c40fc82010c2a083c318829506520c94109862f051e12e42578291063608140fe8629044a0ce414d855505160c040f9830b03f60a34101839f07360c641088321064e0a4c19784c5097a0a5c2cb8503025617dc09e81368c5f002400a8003001e001c00983cd090e1224020823d044e088431381f10c6618640b9817b0306062c0c98631052a0ca4109862f04220c9c10f822506720a6c2ab855505220a2c18d8301040a0c4c0f9463180120054003801304fe18e413e86330c3205cc0bd81830316064c16482d109a618c4140850b05b6) (ReplayFast.packedGroup 0 0x9002a000c0078007002600441e68487091212942268017027e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x10000000100002001000000000202400200000080000000050400400081010260 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002001000000000202400200000080000000050400400081010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x7841d6839504ea075c14b81cd09e2141c0e181b905b60b44318829906660ce414d855304fa0b240c9818b030605ec0b982b102ca0aa41398429081a0f741ec83d70b2602b406c8101018a03b4088808d0132032c077858d0b86167420984170b8118c600480150006003c00883cb089a005c09f8141047e051430a81570a7a14bc13e82c90326062c0c1817b02e60ac40b282a904e610341ee85310b52164c06380ed01b118be000800b00120054001800f000e004c00883c107960f342428487089a005c09f814104fe010411f8145047a18540ab815d02c6186c0db81c1039607540ef8225066a0ce414c85610a8214fc29e852f05360a44145827d075a0c6c17f828d040a0c240fe831306160a3c18084a103c209d40eb82af039a05c40e1817903720b6c16882c90326062c0c182bd02f609e40b98403056205941548273081a0f7429885a90b26031c07680d88c5b00040058009002a000c007800700260f3424284870912010411e861b036e07040e581d503be079c0f78493092e128c25684d3087e11041478291052a0c3c18d8201040a0c5c189820f064a087431286230622080c18c8211064e087c112833506720a642b0853f05360a2c1d682ff06120a32311c009002a000c00783cd0082186c0db81c1039607540ef81e703e20c1c17f828d05160eb429f855505320a6c19c83328c4b0054001800f00220f342268017047e186c0db81c1039607540ef81e703de189c31283190c2e080c1498311098a133c0f8859705fe036414580ed0a2e033c2ee462580120054001800f00220f6c2268017008208fc11e821106420c9c149821f098a133c19a8597053202b406c853f0a7a03140768093019e169c29885dc8c3b002400a8003001e00441e68041047a186c0db81c1039607540ef81e703de0c6430b820305260c4426781f10c3a0bfc19a828b0a7e0a6230dc00100160ef41df83c104fe186c16781af05b20b44140819d087a10fc2208443032a09ac136827104ea06340a48185053a05f40a88175054a05640af862502c9189e000800b000e004c00883c1091209fc30a815702ba058c30d82cf097a100c14982790642189c13a82af02e205e40c082bd0312062c0c881930c460a5431681df03aa072c0e081b7035e0b641688281033a18ac0ca8173031a0afc0bd462d80120054001800f000e004c1e68485090e09fc020823d03ce07bc30b828f095e128c14882810632186410181f103f607e40f98201062e0c7c193821f066a0a6429f853d051609f418082c903c20b440eb82db039a070c0dc46278002002c0038013090a122413f861b059e12842688443051e0a5414082d9036e07040e581d503be079c30b81ee8c37000400583bf0782186c313827507c609c2315c00100160ef41df83c1087a10fc220844304d609b4138827502920ac414e816502a2057c0ac82a48c4f000400583bd0782186c13a83df07c209ac1368149053a0544152815902be189c0b2819102d606240b8818102f1186e30a815702ba058c157861b02e206440bc818903011876000800b0006003c1de83c1079a087c19382110c4218740f8815905fe0a94145815108e609b414e814904d60f7c21e82750c320a02314c009002a000c0078007002600441e68485090e113400b813f0282010411f8145047a14b42a1852709aa135c14c828b051e0a4419a82ff03e20c44101831904220c8410b8293065a131425e82970b2e13c43048101022203fa313c003001e0f2c0cd82c7032609f40c58425030609cc0bd82ab02e605b40b346258006003c1e582b1056605cc0b3817b0556060c139818b084a064c164827c8c47002400a8003001e001c00983cd090a121c13f85270a4a134c26a84d7051609f4140828f05220b1c18c82cf04060b6418881b703e2070417f81cb03be075230ec0010016000c00783c107960f3413f861d0c4209f40f881e905fe078414581d708ee073413981c3055606e40b381b102da0b4c0b982cb02f606540c1818d031606140c9817d059205d416882b305b609d422182808c33000c00783cd04fe07a417f81e10516075c30c81cd05a2070c0dc82da8c430054003801300221214243844d002e08fc0fc82010c3e0a3c30b83110526080c26283190b2e0a440958523027a04dc2fc461f800e004c0088487089a005c11f84af05220c5c107831f064a0a4c19684c5052e165c281812b0bee04f409b461d80120054001800f000e004c00883cd090a121c2268017027e050411f81450a1e146c23c850d05220a2c18c82ff040607c40fc831104020a3c18b849b063e16dc14980c9098a03b406c85968c37000c00783cb0c2a055c0cd82c7032609f40c58425030609cc0bd82a902e60ac40b246198006003c1e5861502ae11dc23c827304fa0aa4164816503260ac40c58173030605ea30bc009002a000c007800700260f342438041047a0c3c10086170522150428e829905160cd417f821f03e20c9c188831f0412080a30bc009002a000c00783cd008208f418c831704060c7c188832703e2087c17f8335051614fc14c46158002002c1de83bf02a6054430a814904d60f0c1e2826d04e2052c151814e8c2b000400583bd077e053414e814f04da0a8c1e382708c27002400a800700261224020823d044e088410c8329043e0a5419a85430531) (ReplayFast.packedGroup 6 0x5040068041047e051430a81570c3606dc0e081cb03aa184c28583a7074607ec18881f306120a3c180828d097212840f082f7073e09d4178861f044a08a419c8235053618e40c9818b030605ec0b982b102ca0aa41398429081a0f741ec83d70b2602b406c8101018a03b4088808d018e03bc2c685a909060a1c315857a8c3f087c193861e8c57005c019823f04ba0dac2cf84650511189e0038013090a121c25184ad051e0a441888319040518be000800b00120054001800f000e004c00883c1079a121c226801704fe010411f823d044e18540ab815d02c6184c285821106420c9c149821f065e131426782250b2e0ce405680d902560a6c06280ed027a155c2aa85530126032409b8291051609f42fb85f90636152c102827903fa18bc13a82af02e205e415e818b0326189c180863903c20a040eb862b039a05cc0e1817b03720afc0d8818d05a60b2c0ca4627800e004c242861303e60c2c189828d051e0e7c28182968c5f00040058003001e004c00883db089a04fc0a081450916123c1f083e30b6e10a42d3462d8002002400a8003001e001c0098011067a0d441e68485090e113400b813f00660504020823f028a186c0db81c1039607540ef86130a160e9c1d1852b0a5a156c29384d509ae0a6c145828f05220ce417f822503e2087c18882190406084c18c831b04220c84102821705260c4c10e832d098a12f40f983090446165c180828d066e04040f0839f046a0444178829701fe13c4304825d09ea15ec143461380120054001800f000e004c00883cd067e0d7424284870912113400b8033008208fc11e861b036e07040e581d503be184c109862d050218bc3138617052a14ac2a1855b0a4e135426b829905160a3c148833505fe0c6c0f8820506220c4c10181f306120c64180828d04220c840f082f7042e0a4c0eb821d065a131426781cd0666165c0e18229067204ac1718237053604f41dd83b1026e0a5c31485f70a02097427b828305120dd42be46178002002c003801300220f042428487089a005c020823f047a18540ab815d02c6186c0db81c1039607540ef81e703de185c148831b040a07f430e828f0972128413a82af0c3205c40f8817903f2080418b820f064a08743128319040607ec0f98309051a18c414c83350666087c19c8327063e188414983b1098a0a6c2cb86390256064c09e818b026e0af42fc854b04f118c600480150006003c1e6827f0a7e18c414582d106020b6c0f081b903ae07340e1462580120054001800f00220f34226801704fe010411f823d044e084419083270526087c19784c5044a0cd42cb8339053204ac2b0853f0c6204f414d828b05a204dc16d85f70372140c0e18297039a0ec40eb828d03c20c2c180461d8002002c00480150006003c003801300220f34252844d002e04fc0a08253008208fc0a28147047a089c30d81b70382072c0ea81df03ce07bc187831304020c5c1078325043a18741088321064e0a4c10f832f098a133c11283350b2e0ce414c80ad01b204ac2b085430a7e14bc06280ed027a0a6c14580a501ae04dc17f85f706120a341d882970a72140c30785ef08fe11f41f083e30c491876000800b00120054001800f077e0f041e680410c3606dc0e081cb03aa077c0f3831904060c440f883070c320bfc146827505160f8c29f855504e20a6430e833307620ce414d4617801200540038013002212142268017008208fc11e861b036e07040e581d503be079c0f785210a4615042578299051e0cd410f83270422185c14984c50bf2165c09b813d025518be00480150006003c003801300220f3424284870912010430d81b70382072c0ea81df0c5e087c31b8295064e18cc1088403041609e41028635052215042ab851d095e0a64145828f05fe0c4c0f8830906220a3410183ad04120a6c1078339064a0ccc10e46358002002c00380130782121430d81b70382072c0ea81df03ce07bc18c820303f607cc31a861904ea1284147830f062208043118317043a0c9410746358002002c00480150006003c003801307820f34242827f0c2a055c0ae816303e20c4414784a104ea0abc0b88179057a062c0c986390c6a0a6429f853d051609f418082c903c20b440eb82db039a070c0dc463980120054001800f079a09fc2aa8553051609f418082c903c20b440eb82db039a070c0dc463780120054001800f000e004c1e68485090e010430d81b70382072c0ea81df0a86156c29384d509ae0a64145828f05220bfc18d81f1040a0c44189820306120c641468211075a085c14d821d06720cca319c0010016002400a8003001e001c00983c1079a1214243861b036e07040e581d503be079c0f783270422082c1028633051614fc2aa851d05320a4418c820303f618d430c827509420a3c18783110402188c18b821d064a083a31ac04103e20c240fc828d04020eb418b829b041e0ce41928333043918ce0048015000e004c24284870082186c0db81c1039607540ef82ff03e207e41008633052215042ab84af05320a3c188831304060c24104828d041e0eb4192829b043a0ce419946338002002c00480150006003c003801300220f041e58485089a005c09f8141001a09fc020823f0286051430a8157062e0c641078203064a07ec188821d065a07cc184828f06020a3426a84a10936)) (q (ReplayFast.packedGroup 5 0xc4c10c820504260c6a31cc009002a000c00783cd008208f411382210c3606dc0e081cb03aa077c309850b0c5a0e6c146862704220ca41938213043e0c6c112820506720c4c14d83090aaa0bfc14546158002002c00480150006003c003801300220f041e58489089a005c09f8141001a010411f8143028a08f411382210c2a055c0ae81630c26142c31683a107360a34313821109aa128c250849b052a0a0413a8329064e0abc109821f065e05c418d8225052e05e4102833909e2141c0fe829b0616154c31c81930316060c15e817b04f205cc20182b102ca0aa41398429081a0f741ec83d70b2602b406c8101018a03b4088808d0132032c077858d0b86167420984170b81189e000800b000e004c1e08485090e186c0db81c1039607540ef81e70c2618b41cd828d060e082c3138205050218bc14784af09420a4413a83190c32080c0fd83088c5f002400a8003001e001c00983cd090e186c0db81c1039607540ef81e70c2618b41cd828d060e0c4c188830904060bfc18c828b0a3a0a42316c009002a000c0078007002600441e68485090e1224020823d044e088430d81b70382072c0ea81df03ce07bc309850b0c5a0a5419482130c5e12f4201829304f20c8430b828f061e0804314829b0672089410f8327063e082418b820305220c4428e81f105fe0a2a314c009002a000c007800700260f34243861b036e07040e581d503be155c2aa829105160c6417f8203062207c230bc0010016002400a800700260f0424380410c2a055c0ae81630c3606dc0e081cb03aa077c309850b095e128c2508291050209d418c82af0c32080c0b881f103f605e40fc81f3057a08040c5831703260c7c31c83270536087c19c82248c5f00040058009002a000c0078007002600441e083cd0082186c0db81c1039607540ef86130a1618bc30b820303f618a425c84a309420a0413a861903e20c240fc828d04020e7c30f862b044a0a2c19c8555053518a6000800b00120054001800f000e004c0088351079a1214243844d002e04fc0178141001a010411f81450c3606dc0e081cb03aa077c0f381ef0c26142c147830f062208040f8830705fe0a34145839f0a2e155428e85150a260a6c1488339062e0894107821f064a0c9c196831f052e0a4c26284cf0b2e036409580ed027a033406780d1026e17742fb84930a02174427a850504b2118c2f246178012005400380130022121c2268017008208fc309850b04120c6414885210a46155c14d8339044a087c193831f052613142fc8597026e04f4095462b8002002c00480150006003c003801300220f0419e8351079612142268017027e) (ReplayFast.packedGroup 2 0x2400a80070026121c24480410c26142c31382110c360a442ab84d705360a5419c8327044a087a30dc009002a000c007800700260f3424284890082186c0db81c1039607540ef86130a1618b41cd828d0c2a0a3c31c82950ab6149c14d828b06720bfc1128309043e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x10000000100002001000000000202400200000080000000050400400081018260 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002001000000000202400200000080000000050400400081018260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
set_option maxRecDepth 65536 in
private def pr_19 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x188c0f1827d03b20b240e782d1038a06bc0dd81b70382072c0ea81df05fe07c431782810882184c1388159054918be0048015000e004c0088485027e0504129827f008205140a3823d044e0b6c16e81b905ca0b4c0e182cb039a0bac0ca81d7031a078415f830104f207cc185845308060c4c310828d050a0a3c108832106d20dbc25c849b064e087c1978225066a08a419c82990466158429b829b07720ec41d68573052e0a4c1b98503098a0a0c2fb849d01ce17c407680d48c5b002400a80070026121c020823d04160c6c1088291064e150410f83350531184e00480150006003c003801300220f2c2428487089a005c09f814104fe010411f8145047a128c256828f05220c4418d8203040a0c643098313042207cc184832706020a3410f81e1044a0cd40eb8339053207342b0852f03860a6c0dc83ad03620a4c16984c5097a0b2c0ca818d030a05f40ba82b302ce0aac139840d07ba14c42cc85a901b203b406346238002002c00480150006003c0038013077e0f2c242848704fe010411e853d0a36108c2128299052209c4139833506360a9410f820502b20c9c0fe82ab042207d40b3862106320c0c15981f30406078c0ba830103b205f40f081cf030a075c0e2818d039a06ec0ca81c30c4e06740dc82d305a218ac16d81f105020c44251828e8c3f00040058009002a000c0078007002600441e083cd090a121c1e8844d027e0504006827f028a142c1d1861f064e084410582050c4207cc0f581e303b2073c0e281bb0c460a4418c82030c4e0b4c31581f1061207e4188828d04020a3c1cd83170972128c250849b063e0a0413a8293056212f40b9817b0306062c0c9819b059e0b640db81c1039607540ef86290516189416882c904fa143c211850d0b6e163405b80c5011918a6000800b0006003c1df84750c5209c40ac82a48c5700040058003001e0efc1e083cb079a09fc0f481e103ae07340e181b90c560a0416d82d10c5a09f416382c9059e064c16c818b036e060c0e0817b039605cc0ea816d0562077c0b3827505fe0f8c145827108ee0a9413982ab02b118b6000800b0006003c1df83cb079a09fc2118479084a09c41458273054a0bfc0ac81df055607540b381cb02da07040b981b702f60b640c182cf0316066c0c9462b8002002c001800f077e0f041e583cd04fe1104221827104ea0a94158815902e605ec0c1818b032618a414582ff03be07540e581c1036e06bc168819d0592065413e818d084a0614139817d055605d415981668c53000c00783cb08ee11e4139827d05560b2c0b38195056606340ba818502f9189e0038013090a06c416e81b90502070c25181cd051e075c18881e103e207a2312c0070026121418082ff03c207c40eb8311039a0a3c0e184a303720b6c14046238002002c00480150006003c003801307820f3413f851d0a3612b4255828b04fa0a0413a8301056207840b981d702f607340c181c3031606e40c982db05a20b22310c0070026121424381fb0626080c1478319095e0a4230fc0010016002400a8003001e001c009801107820f342428487002e007c09f80330282094c13f8041047e05140a3823d044e087c197822504520ce411c829b0aae15542a98291051609f418d82c7040a0b3c0fe81f50606078c0ec81cf038a06ec30f83d307aa0f8c220827505020ac416e817305a605ec1658183032a062c0c68193057e0b2413c82d108a6100c16d81b90386073417581d7050a078418081f3061607ec189828d04060a3c1cf839b06d20dbc18c84b9052e0c842788293098a152c2fc810d022203bc2ce85a1048e09742c0461f8002002c001800f000e004c00883bf07820f2c242844d002e09fc11f8271054a056430f84a308860a3c13a8313056207cc0b9830102f607840c181d7031607340c981c3059206e416881b1035e0b4c0db82cb038206540e5818d03aa061415f81df02fa09e417f8175080607c418482b306220a340b3820307360aac309827305260f7426284cf0a9616642fc812b027a04da30fc0010016000c007801107820f2c1e8844d002e04fc0a08253001a09fc11f8145028e0a0416c82dd036e0b4c0e082cb039606540ea818d03be061417f817d03e205d430e82790806187c13a858d056602340b380c5055602b40588273085210341ee8599090216a230fc00b0006003c003801300220f6c24283d1089a04fc0a081450916123c250828f06260c441848203051a0c641cd832105261314267854b0bf202fc07380c501da024c06485a7085216da30ec0010016001c00983c1090a09fc15e82bf031605ec0c9817305920ac4168827505b612840dc828f03860c4c0e681f303ae0c040f0461b8002002c00480150006003c003801307820f34242848704fe01042ad85270a4a134c26884d509ae0a2c13e828104ea0a3c14882b102e605ec0c1818b03260b2416882db0372070c0e681d703c20c040f98313040a0c6c10982190c2a087c285822506720a6a30cc0010016000c00783bf0796185c0ab815f0552056413982a507b209c230bc0010016003c1de83bf07a209b40a5814f02a60a8c0a88271053a0f140a4826a8c2b002400a800700261224020823d044e088410c8329043e0a5419a85430531184e0038013090e1224020823d044e088425684d305220a5418c83290641) (ReplayFast.packedGroup 5 0x89414883390aae0a6a316c0010016002400a8003001e001c00983c10796121c244827f008208f411382210c2e055c0ae81630c320fcc1ef843d04f209d414082af02e205e415e818b0326066c16782d9036e07040e581d503be07f40fa830303c607640e781c503760b74169862d052a0ca430e827d0aa6146c212829b052209cc19c82a9044a059410f82b1064e05cc108817b0c420c6415f81f304060634312819505a2067230ec0010016000c007801107820f2c2268017027e050413f8041047e051411e82270c2e055c0ae81630c320f241f983df087a09e413a8281055e05c40bc82bd0316064c16582c9032a0b440c682db0c3a06e40b281c30552073413981d7081a0f740f0830103e60c2c310828d04220c841cf839b064e0a4c19784c5097a0a5c2cc84f10202167408880ee8c5b00040058009002a001c00983c1090a09fc30b815702ba058c30c83f307be10f413c827505020abc0b88179057a062c0c9852509aa09f414782c906260b440f982db060206e40f081c303ae073230ac001001609fc30c843d05021854109862d040a07f430d81f505a60c0c16e81e3037607640e781c48c5b001c009848709120c6c316829109ae0a5230dc0010016000c0078007002600441e083cb090a1224226813f028209fc0208145047a185c0ab815d02c618641f983df087a09e413a8281055e05c40bc82bd0316064c30d8165055209cc214840d07ba109413e82c905a20b6c0dc81c3039a075c0f0830103e60c4c310828f042212e426a8295064e087c19a82990a6214dc30785a9027604f4097461b8002002c0048015000e004c1e0848904fe010411e861907e60f7c21e827904ea0a0430d82b1052a05cc0bd82bf031a06540ce82cb05a209f416d853d03720a640e18335039a087c0eb832703c20844180862103e51866000800b00120054001800f000e004c00883bd07820f6c242848709120f44226813f028209b413f8041028a08f4113822104d6052414e81510c3205940b5817102f206040c481910c360a5419482130c3e18b410281fd03ea188c13a848b091e124425084ab08860f8c147829105020c4c0f981eb03c607640e781c503760b74169862b03e20c24188828d04060c641088321064e087c1978225066a0ce414c85610a7e14f4299852f05360ec41d68297052613c429c84bd0b6e02dc08480c50222024c07985a7081a170a311c009002a000c007800700260f34243827f008208f4158817302f6060c0c581930c460a2c29f851d0c520a6414882d3066a087c19382110c420c640f9820303d6189c0f181bb03b2073c0e246238002002c1df827f0606)) (q (ReplayFast.packedGroup 2 0xafc0c6819505960b4c16e81bb038a073c0ec81e303d607cc3108211064e087c112833506720a64285829a8c2b002400a80070026121c24480410c2a142c31682050416084430e82950ab6135c14d829106720c6c1128213043e086230ec009002a001c0098487008208f4113822106520c9c109821f0636) (q (ReplayFast.packedGroup 1 0x89c110861702ae18641f983df087a09e413a82810c2a0a2c29f85550a4e147423b8479052a0a44139827d06520aa4109816506360ac4102817302f6) (ReplayFast.packedGroup 0 0x40058009002a000c007800700260f041e583cd090e122413f8041047a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_19 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_19).2 = 0x10000000100002001000000000202800200000080000000050400400081014260 := by rfl
theorem last_19 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002001000000000202800200000080000000050400400081014260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_19 ok_19
set_option maxRecDepth 65536 in
private def pr_20 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x190481)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_20 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_20).2 = 0x800000000000000000000000000000008000 := by rfl
theorem last_20 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000000000000000000000000000008000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_20 ok_20
set_option maxRecDepth 65536 in
private def pr_21 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x9cc30d8157055205943178633051e0694250819d04ea0654158818d02e60afc0bd463180120054001800f000e004c1e684850a3a146c25684af051609f4140828f05920c4c0d2830905b20bfc0db81df038207540e546358002002c0048003001e001c0098005077a0f0419d83cd090a121c244813f0282094c1398143028e0d341a1861b02ae0aa40b285850c2a012403f821f00ba020430c804d00fa18d42b2828f0ace0e0c149831f0c620a4425684ab050209d430f82b102f605ca318c631062e07bc100830e8c73000c00783cd03ca0bec0ee828b03a611e40e4827d037e0b240da81ad034918c600480150006003c0038013079a12240f6830d03fe0c5418e863705160bf40ee81d3039206fc0da81ad05ae069414082c909a609f414a853d0aa618c414c46378012005400380130912010429f85550a4e0a6414d829506720c94199821c8c6b0004005800700260f04139861b02ae0aa40b284a309420a0413a861f056205ec0b94633800e004c24283ab075218bc149828d051e0c7c25183170502080416c81f9036e0c1c0e081e70396077c0ea46318002002c0048003001e001c0098005077a0f0419d83cd090e122409f814104a6050c0a3834d06860c340ff8315041a0c8c10d83310c5e1614311829b00fe087419b8081064a08b403e831d0aca0a4c1c185668c5f0eac1d48293051a0c7c182831704020c3a316c009002a001c0098489008208f4113822104320ca410f8295066a150c14c462b8012005400380130912010411e853f0a4e0a6414a8335043e0c9a312c009002a000c00780070026121c2448041047a187429f85270a3a11e414c8295052209f419a82c9034a0b640db81c1039607540ef81e7060e07e41008617041e18a4192461d80120054001800f000e004c00883cd07b6121c244844d002e010411f823d05160bf418381f90402185c107861d0522150428d84d70532169c14a83350126087c0628327015a0c7c2cb84c50525187600480150006003c003801300220f6c24484a5008208f430e8295064a18a419a82990a8214f429985a70c4a040c2f7811101f118a60038013002212142268017047e087c1968327052e084418f83190526080c26284cf0622165c147812b0a0604f409b85f68c3b002400a8003001e001c009801107b612142268017008208fc11e85430a4a135414c85a7051e0cd40498311043e03141018219015a0c642cb8321098a0a4a313c009002a000c007800700260f3424384890b0a1854024807f043e01740408619009a01f4108861f0c4e149426b827d05220b2418c81a504060b6430e81b703be07040ea81ca8c4f002400a8003001e001c00983db090a122425282950c4e0a3c18681ff0c520a642a0853f0a7a17bc2d380f90222040a314c009002a001c0098011090e12942268017008208fc31485550a3a0a6c14885ef06720c540528333018a087405683250b2e083c18e84c5062e0a4c100838f061e0c14146462980120054001800f000e004c00883cd07b6121c2268017008208fc14582fd03de0c3c10082070c520a442ab851b0536169c19c80930666031410e80ad064a165c107831d098a185c1498307071e0a32314c003001e00441ed844d002e08fc18c83170406083c18f8311064a0c1c10e828d0c460e3c2d382930126131406280ad0b2d189e00480150006003c003801300220f341ed8487089a005c020823f097212bc1488319040607ec31081f904020c5c107831f064a0874311827d0592069416c81b70382072c0ea81df0c4a0a6419983390536155414585a705fe024c18480c5051a02b41c78597098a0a4a312c009002a000c007801107b6113400b813f0282094c11f8145028e14fc29785370b4e024c06280ad0186165c240860e8c47002400a80410a7a154c14c829b06720cca310c009002a000c0078011079a113400b8041047e07c431081df03aa072c0e081b705b20694164827d0a1e14f42a984790a1a0a6414d828b0b6e0ce417e80c9066607bc18380ed043a07dc14680d9064a07fc1c78597062a131418e82928c43002400a8003001e00441e6844d002e010411f81e705fe07bc183828b03ee0a3429f855503fe0e4c1c7829905360c5419c820d06660c8c10e832b064a0a5c18e8293098a140c2cb85f7025604f409b461f8002002c00480150006003c0038013000a00441de83c106760f342428487091204fc0a082530082050c0a3834d068612f41fc84010806159413c8567057e0e0c0c68293032a0c7c0ce8209034a080c16c81b70382072c0ea81df03ce07bc0fb81ff0c3a0a5430f828f095e0a4418b831504020c740fc832503e2087417f828b0a7e155414c829b06720cca30fc009002a000c007800700260f342438311061e07c410082ff062e0a2c28e82908c3b002400a8003001e001c00983cd090a149c26a828b051e0bfc18881f08c37000400583bd077e054c0a8861b029209ac1e183c504da09c40a582a3029d186e000800b077a0efc0a6829d029e09b415183c704e118660048015000e004c2448041042e0c9c10e82950a86156c14c829b06720cca30bc007002612142438209062e080c1488311095e0a3a30ac009002a010411e8225066a0ce414c85610535184e0038013090e1224020823d044e088425684d305220a5418c83290641) (q (ReplayFast.packedGroup 6 0xa340f08393071e075c14b8293039a140c26281c30bee06e405f82db018a069c04682cb0b1a06541f9818d057e09e2312c0070026121409f80330282094c0a281470c3605cc0bd862b0c5a0bfc18081f1061207840fc828d03ae0bc41008393071e0d940e682e9062e070c107831f03720c9414982db043a0cb431484c5034e188c14b827d09e2141c28182cb0bee0654073810d031a03b408882bf01aa03fc13c85f10c0a114c24f825d050a0a1c1b7836906da1602310c00b00120054001800f000e004c00883cd090a121c244844d027e050400681450c3605cc0bd81830316064c316819d0592065413e818d0a1e149428d8423084211e42868623057e0a54148828b043a09e417e832503de083c18b820103f20c3c14784b90942126c31085b707e602dc2c680c5011918b6000800b00120054001800f000e004c00883bd077e0f342428487089a04fc0a0800d028a186c0b9817b0306062c0c9819b034618ac108820b040a0ebc1d583a90a160a3431686350c620a4418c820303f60c240f481e103ae07340e181b90c4a06940ce82c9032a09f40c6850f0846108423c850d030a0afc138826d051605f413c81750c260a0416b81b5037e07240e981dd05fa0c1c188828f0972128424d861d0b6e0fcc05b858d018a0232309c00100160f04139843d088609ac13a814905660a740b381510556056415246258002002c001800f000e004c1de83bf07820f342428273035a06d40df81c903a6077430f828b08ea11cc23c827104da09f4312828f06220c1c0f381df03aa072c0e081b7035e0b640d38281059610f4221819504d609d40c68149030a0a740be815102ea0a94159815902ce0aaa312c0010016001c00983c104e6186c0b9817b0306062c0c984a309420a0413a82db0c4a069c1658195031a061415f817d04f205d41f982b304d6059c0a482ab053a056415281508c3f001c009848505fe0bf40ef830703aa0c440e5828f0382128c0db82d9050118ae0048015000e004c2438489008208f431582910a82155c26b8295064e087c112833506720a64285829a8c57000400480150006003c003801300220cf41a883cd090a122409f8033028201040a2823d044e186c0b9817b0306062c0c9862b0a160e741cc8397074e0e8c146862f04260c6c10281fd0616187c14784b909aa128c24d829505020c9c10f832f044a0a5c114833909e2141c11a829b0aaa154c145827d06020b240f081a503ae0b640e681b7038607040dc81cb05b6075417881a703be0b2c17f8195061206340fd82bf040609e418c840306420a4c26285030bee039c08680ed0222035407f85f10c0a127c12e857b050d187e000800b00120054001800f000e004c00883cd07b61224020861b02e605ec0c1818b0326066c0d183130612186414a8327043e089419c829b0aaa154c145827d05fe0b2430f81df034a06d40ea81bf039607240e081d3036e07740d782d905fa069c1408307059610fc2208311032a169c101818d0126184c15f80c5052609e405f84c5097a133c2a585f88c33002400a8003001e001c00983cd0c3605cc0bd81830316064c293852509a60a2c13e828105fe0b240ef81a503aa0b640e581c1036d18be0048015000e004c2448041047a089c11082190652087c14a82250ab60ce414d462b8012000c007800700260f34242861b02e605ec0c1818b0326066c0d1862d0c6a18ac3178213051609f418d82c90c3e08140d281b5037e07240e981dd05fa18641d783ab07520ee41db828d060e18cc14783130c760c240db82ff0382077c0ea81ca8c33185410f86188c37000400583bd077e0f04139861b02ae0aa40b2816d0562059c13a82ab07be0f841f1815904d609b413882a50292054414e463b8002002c001800f07820f6c139861b02ae0aa40b282d9050210fc22084430b4e09d404982b1018a05cc05680bf0c7605ea319c0010016001c009801107821214244813f0282094c1398041028a051c11e82270c36055c154816509721354250849b052a09d419382b1043e0cbc0b98335052e05ec14c8507030614bc0c581930c6606dc0e081cb03aa077c17f830903f6080c18c83210526131428185f701ce03b406a80d70be211f4307463b800e004c0088489089a005c00c813f0282094c020823f028e08f4113831306220c2410182ff0632077c19081d50526072c17384c5099e17dc0e08597036e0b8412081af05b2069c14082cb09a6065414a818d064e0afc10f832f04f2089414b845304521404142823305060d641b985728c3f000400583c104e6186c0ab82a902ca06b416b81a505020b24221819304ea062c158818302f605ca317c009002a001c0098489008208f429e852505320a5419a821f064d18d6000800b0006003c0038013000a00441e083cd090a121c139861b02ae0aa40b2816b02e205e425e83f90802100c13c82bd0316064c0cd81a3035606cc0de81c703a2076c31c863507560ea4149828d0642082c102863105220c6410181fb061218bc315828b05fe077c0ea81cb038206dc319828f06220c1c17e81dd03a607240df81b5035a0b5c0d28281033a110c0ca8275031a0ac415f817b02e518ce0048015000e004c2448041047a1354251829505020c9c16c821f034a0cd416482990a7a09f2317c0010016001c00983c1090a) (ReplayFast.packedGroup 4 0x80c0fd830903d218640f0829503ae07340e181b905b6069c31a830703f20c44100828f062e12e4250849b041e0c7c1928293098a12f430a828b0c3e06940ce82c9032a09f40c6850f0aa6108c210850d057e0a6c2db8279067202dc11280c50c5202341f9858c8c2b002c00480150006003c00680410c3605cc0bd862d0aaa11d42398479053609f419c82cb044a06541968629031a0a5c15f850304f217dc1f980bf0b1a031404646358006003c1e6861b02e605ec0c1818b0326079c17e81df0516075423c81cb04fa070416481b705b20692317c009002a000c007800700260f3424284870912010431582110c5a18bc31a86150b0a012402e80590c42069416c81b70382072c0ea81df03ce07bc0fb81ff0c720a3c18782010c6e0a2c17f81f10622185c101820f06320a442a0855709ae0a6414d829506720c94199821c8c6f002400a80070026121c316851d0c6e0a4410783168c73002c00480150006003c003801300220f342438489027e05040068041028a186c0b9817b0306062c0c9819b034606ac0d981bd038e07440ed863903da18ac108862d097212bc26a84a109360a4414a8319062a080c10681fb064607cc312828b0a7e155423a847308f218dc14c829b0c4e09f4107831d06720c5c1998201065607e40f8830703d2))) (q (ReplayFast.packedGroup 3 0x9b4138861302ea05f40c2818d032a187c146839708f218dc13e820105960c3c0d381ef035e079c0db81df038207540e5461f8002002c001800f000e004c1de83bf079a1214243862b0422186c25184ad087e1104147829104da09c418c8613040605d4188817d03e206140c68195033a06940d681b5037e07240e981dd060e187c0f3828b03be11e40ea827d03960b2c0e081a7036e06ba30dc00b00120054001800f000e004c00883cd090a121c244844d027e05040068041028a186c0b9817b0306062c0c9819b034618ac108820b040a18b414082d7036a06fc0e481d303ba18bc1ce8399072e0a3431882910632) (q (ReplayFast.packedGroup 2 0x10fc220828f05220a5413682710632184c1018175062205f40f88185031a06540ce81a5035a06d40df81c903a6077430f828d072e18dc14582fd05fe07bc0ef830f03aa08040e583170382083c0db8325035e08740d38623059609f231bc0010016000c007800700260ef41df84850c36128c21f8441051e) (ReplayFast.packedGroup 1 0x800b0006003c0038013077a0efc1e68485090e122431582110c5a186c25184ad09a6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_21 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_21).2 = 0x10000000100002000000000001202000200000080000000060400400090010260 := by rfl
theorem last_21 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002000000000001202000200000080000000060400400090010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_21 ok_21
set_option maxRecDepth 65536 in
private def pr_22 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183cb001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_22 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_22).2 = 0xa0000000 := by rfl
theorem last_22 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_22 ok_22
set_option maxRecDepth 65536 in
private def pr_23 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x44242848707da109423b83dd002e04fc0a0823f028a10342148625098a133c2cc80ad01b204ac06280ed027a02ac06381370b5217e4298852305320a44306833309aa087414782170622084418c82028c47005400380130022121c1f683dd002e08fc31283090c460c8414984c5099e166405680d902560314076813d012a032409b85f90a460a4430f831b04091896000800b0012000c00780070026001400883bd07820cec1e68487091204fc0a082530286051c1a6834307560e641bf83830b0a012403f805d0102013403e856707de1592309c003001e001c009800500220f34244842508ee09f414580410c3605c40bc83ff097a0fe4200840304f20af40c581930592069416c81b70382072c0ea81df05fe184c311821106420a4c1d58399071e0a6c14683390c2e089414a821f064d188e10582050c45184e000800b0012000c00780070026001400883bd07820cec1e683db090e12241f683d7084a11dc1ee8017027e00cc0a0825304fa0a2c11f8143028a051c1a68343081a10a430d81f306120c0414681e105ee0ea41cb836503ae0bc42c281cd009201fc0e1805d010206e4171804d00a2016403e82db0aca069c2b382cb0892112c0ca82c5031a0afc0bd82b704ee0d2c1aa856d05060d841a7834508b6160413d825d083e168c05780db01de047c06280ed0222049c04780c7020204642d48595090611f414385d306d61114144846b0b21188e0038013090a121c0fd831304060a3c18c84af0521185600480150082086430a821f0a16089419c829a8c3b002400a8003001e001c0098011079a121c244842508ee09f41458041047a089c110861b02e205e42a8855b0aae158414a829106520c54109831b040a18741ce8399072e0a3418381f904020c5c31184bd08060a4c13c8321057a0c640c58203032607ec1648309034a0bfc16c81df036e07540e581c08c47002c001800f000e004c008848507da0f641eb83dd002e04fc0a08253001a08fc0a28147081a10a43118481096a13142d482930162031c0908321018a03b40938319011a025406c81170406187c2c9831107e60a3c25184a10b19188e0058003001e001c0098011090a0fb41ec83d7084a0f7400b813f0282094c0068041047e050c0a28147047a103421482270b3202b406c8101025603140768111027a023404a8099018e032406580ef026e16a425b861f0c420c7c190832706320cbc1018297062213c4147859d0946128424d85070b1a170c20b84130b81187e001800f000e004c0028011079a12141f683d7084a11dc09f814104fa0a2c0a284290c3605c40bc8279057a062c0c982c9034a0b640db81c1039607540ef82ff06120c4c14784a1093616dc1f785b48c3b000400580090006003c0038013000a00441de83bf07820cec1e68485090e12241f683d907ae109423b83dd002e04fc0a0825304da09c413e828b008208fc0a18145028e08f41a68343081a10a430d817102f2161414c8049066a017410f804d064e084418c820303f6187413a861f051e12e424d8623051a0c1c18481f905fe08040ef831703aa0c7c0e581c1036e0b640d282c90326062c0c182bd02f609e40b98403056205940af8159054a054414e814904d60fcc2c9861301b204ac1f780ed027a031c09b85a9090218841bf83830acd188631082928c47000c0078011079a0fb4212847707ba005c13e828b047e0e4c1c786230316064c16481a505b206dc0e081cb03aa077c17f81f103f2080418b820f063e0c94149832d098a12f414b85990a0604ac2fb813d026d188e000800b0006003c00883bd077e0fb41ec83d7084a0f7400b813f0282094c1368271047e050c0a28147081a10a430d817102f2060c15e817b04f205cc20182b102ca057c0ac82a502a20a740a4826b07e6164c05680d9020204ac06280ed022204f404c80c7019603bc09b85a909021884149831d064a0cb414b84f10a0e170c2ce8413082e1702310c54b0bf1187e001800f00220f341f6842508ee0f7400b827d051608fc30d817102f20c4418781f1060e080417f828d062e077c1c7831f03aa0a4c0e584c5097a133c0e08599036e04ac16c813d034a04dc16485f90326152c0c582bd04f1187600580070026004424283ed07ba005c09f8141047e0514214848b091e12841478311061e0c1c100828d062e0e3c18f8293098a12f426785990b6e036407680c88c3700040058003001e0ef41df83c107b20f5c13682710296053c151815702ba058c0b582af02ca09d40af83df02b209ac152814902a20a7230cc0010016000c007800700260ef41df83c1079a12141ec83d7084a11dc136827104fa0a2c0a5814f0546055c0ae8163095a12ac257828104ea0a3c157831102e20c1c0bc82fd030207740c481d30322072416381bf034606d416b46178002002c00480150006003c0038013077a0efc1e083cd090a121c1ec83d7084a11dc136827104fa0a2c0a5814f0546055c0ae81630082150c2ad84d309a2135426b829905360a0413a828f05220ce4157833302e208740bc8217030208440c483190322080c163831103460c1c16b82fd036a07740df81d3039118560048015000e004c2448041047a089c11082190652087c14a83350a860a62309c01107da0f7400b813f028208fc0a284290b2616dc06c80ed0191) (ReplayFast.packedGroup 5 0x128c256818b051e0a440c9830d059207fc0d28315035a06d40df81c903a6077417e862703dd188e000800b002a000c0078007002600441de83bf07820f34242848707da0f641eb842508ee0f7400b813f028209b4138827d051608fc0a2840d0852186c0b88179030206240c882c7034606ac0d981bd038e07440ed82fb03da18943118281094612b4269843d08860a3c148826b04ea0c340a481ff053a0c540a882a502b2057c0b282b102e605ec0c1818b03260b240d281ad036a06fc0e481d303ba0bf40f78627052613142cc80ad01b2031407680ab018e183429885a88c47002c00480150006003c003801300220f34242848707da0f641eb842508ee0f7400b813f0282003413e828b008208fc0a2840d0852186c0b88179030206240c882c70346189416b81b5037e07240e981dd05fa07bc0fb81ff0c4618a43138293098a133c2cc80ad01b2040409580c501da044409e808d012e027405580c7019603bc09b85a90bf214c429182910c1a14ac26984d109aa14a42c6828f07e60c3c1008317041e085431584f10c32142c1ce839705360a5c1468339060e0894188832d0406085c10883188c33010411e8299066a186414683070c2e0c441d78203052e0c6419682170421186602083a907260a6c14b833906660caa315c00b0006003c002801107b610941ee8017027e00940a0823f028a1034214859d0b86105c1f383f10b7209342e44627800e004c243804106420c74313821d0c560a4418c82030c320c1c14683a9072e0e4c14d8339044a187a30cc009002a001c0098011090a12241f683dd027e05040208145047a1034214822703f20c44100828f062e12e426a831f052a0c9c10f832f044a0cd419c829b075e142c14b82990a0e14c430785a9027604f4097462b801200540038013091201042a084d7052a18ac14c850b072e0a6c14683390c320894101821f04120c9c18f462b808208f419a8333043e0ce4193829b063e0ea4104828d04061862314c007002612142438207062a0804148830f095e0a3a30fc01107da0f7409f8141028a1034214821d065a0ccc14b82990a6214cc29c85a90c1e04bc09e813a8c4f001c009848509120c94313829504021354187828e8c47000c0078011079a0fb4212847707ba04fc0a0827d051601040a2840d0852186c0b881790c4a09e415e818b03260b240d282d9036e07040e581d503be0bfc0f881f90402081c311828d07520e5c1c9829b0672089430f8293063a189c10e832d06660a5c14c85310a6614e42d4860f025e04f409d4627800e004c2438489042e0c9418f8295062e135c148461f802a000c00780070026)) (q (ReplayFast.packedGroup 4 0x54001800f000e004c00883bd077e0f041e68485090e12241f683d907ae109423b83dd002e09b4138827d0516010411f823d044e088431286150ab6155c2b0829505220ca4109831b040a186c0da81bf0392074c0ee82fd03de07dc0ff861d0502128c21e8443051e09ac13a831302920a740a882a502b2057c0b282b102e605ec3118293098a12f42678599025604f409b862104f20afc0c681950596069c0d781b70382072c0ea81df05fe07c41848311051a080c1cb83190532084419a821f064d188e00480150006003c0038013079a121c24484770516010411e8227044218542ad8557052a0a44194861b036a06fc0e481d303ba0bf419086230632080a30dc0010016000c00783bd077e0f041ec83d7084a09b4138827d0c3605c40bc81810312064416381a3035a0b5c0d28281059210f4221819304d609d40c5814903060a740bd815102e60a94158815902ca057a311c009002a001c0098485090e1224020823d0c2a156c2ab8561052a0a440f781f703fe187414084a3051e0c44187830704020a3418b8397063e0a641938335043d1856001800f000e004c00883cd090a121c212847704fa0a2c30d817102f206040c48191058e068c0d581b3037a071c0e881db05f607b431286150426188c25e84030c260a4c13c8281057a) (ReplayFast.packedGroup 0 0x800b0012)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_23 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_23).2 = 0x10000000100002001000000002202000200000080000000060400400091010260 := by rfl
theorem last_23 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002001000000002202000200000080000000060400400091010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_23 ok_23
set_option maxRecDepth 65536 in
private def pr_24 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183cb001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_24 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_24).2 = 0xa0000000 := by rfl
theorem last_24 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_24 ok_24
set_option maxRecDepth 65536 in
private def pr_25 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0x12d41e886130c2e18542068415081e16dc286851f07de169c2da85550a4e10ac1fb824b08ce171c13386028c3700442168431027e00fc0a08143028a10dc21c85cb0216044407f861509b6186413486048c33002c00a800f000e004c0028011094a11342168431002e04fc01b814104a6003411f8143028a051c21b84390b9602ec070810b024603140768111024e023404a80c901fa044c2cc8593096a131422d83d10c26185c30a840f0b6e143428f83ef0b6a0fcc2c684a30c3209842f94619801600540078013000a0044226842d0862005c010813f0282094c11f8143028a051c21b84390b9602ec070810b024603140768111024e025406480f1022616642c984b507a2185c30a840f0b6e143428f83ef0b6a0fdc12485ac8c2b002c001800f000e004c002801107960f6c252844d085a10c400b8019003a04fc0118033006e00fc0a08253001a08fc0a18145028e10dc21c85cb017603840858123018a03b40888127011a023c04880c701de03dc07e80ff022616642c98481098a117c22d824107a2184c30b85a30b3a16a412e846f048a0f242cd85910b1a10ec1258499094612b4269861508220fc426e86190bd609a430d860b04c217ca30dc00700260044252844d085a10c400b813f0072050411f8145086e10e42e580bb024603140938097014e044c2cc84c508be153c27385bf04c617d230cc011089a10b42188017027e00bc0a08253047e05140a384370872172c070812301da049c06881130b32120422b82590bc518560058009002a000c0078007002600441ed84a5089a10b42188017027e00f40a08253047e050c0a28147086e10e42e580bb01c2048c06280ed024e024c04d80a90192044c2cc8593096a0f4430985b70a1a0fdc2d385550c2a137c2e382670a12180a30ac011089a10b42188017027e00bc0a08253047e05140a384370872172c070810b024603b408881270196034407b81130b32120422d84570b8613a430a85eb04b2178a30ac00700260044252844d085a10c400b8021027e00dc01f8141047e051421b84390b96042c0918111024e03f407f81130b32131422d82690c2a182c12482610be5185e0058013002211342168431002e04fc0a08253047e05140a384370872172c070812301da049c06481130b3212d4245848f0b6d1856003801300221294226842d0862005c09f80370282094c11f8145028e10dc21c85cb01c2042c09180ed0222049c06480cb01e203f407f81130b32164c25a84c508b616dc2e183f709d216b430582610be5184e005800f002210b42188017027e050411f8145086e10e42e5810b022203bc1e983d50b39) (q (ReplayFast.packedGroup 4 0x186c2d2861d0c2e09a427b860b04ce17fa30bc00b00120054001800f000e004c002801107b61294226842d0862005c09f8031006600f40a08253001a08fc0a18145028e10dc21c85cb017603840858123018a03b40888127011a024c04a80a10152032407780f7022616642c984b508b60f4430986170c2a1034231840f0b6e143428f83ef0b4e16d428c85550a4e14541f9858d092a186c2d2825d0c3a17ac12d85e704ce180230ec00b002a003c0098005002211342168431002e04fc011814104a608fc0a18145028e10dc21c85cb0176038409180c501da049c04a809b0192044c2cc8593096a0f4430b8615082a103c2db850d0a3e0fbc2da842b07ee186c12585c48c37002c00480150006003c0038013000a00441ed84a5089a10b42188017003a04fc018803d0282094c006823f028605140a384370872172c05d80e1024603140768127011a02440498095014202a406481130b32164c25a83d10c26185c30a840d081e16dc286851f07de169c2da85190aaa149c28a83f30b1a125423682450c3618742cd825b0bd2099c300461d8016002400a8003001e001c009800500220f6c252844d085a10c400b813f004600f40a08253047e050c0a28147086e10e42e580bb01c2048c06280ed024e024c04a809b0152032408985990b26) (ReplayFast.packedGroup 2 0x58009002a000c0078007002600441ed84a5089a10b42188017027e00f401f814104a608fc0a18145028e10dc21c85cb017603840858123018a03b40888127012602a406480ef01fe044c2cc8593096a0f443098615081a103c26d85b70a1a169c2aa85270c32)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_25 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_25).2 = 0x10000000100002002000000000202000000000080000000010000400081010200 := by rfl
theorem last_25 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000100002002000000000202000000000080000000010000400081010200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_25 ok_25
set_option maxRecDepth 65536 in
private def pr_26 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x27049d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_26 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_26).2 = 0x2000000000000000000000000000000020000000000000000 := by rfl
theorem last_26 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_26 ok_26
set_option maxRecDepth 65536 in
private def pr_27 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b0485)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_27 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_27).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_27 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_27 ok_27
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
      exact peel_all [17,145] _ (Reuse27.last_27 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      by_cases h_96 : (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1)
      ·
        have b96 : plus l z d 96 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 31 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_96)
        by_cases h_32 : (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1)
        ·
          have b32 : plus l z d 32 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 31 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_32)
          exact peel_all [65,193] _ (Reuse27.last_26 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b32,b96]) rfl
        ·
          have b32 : plus l z d 32 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 31 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_32) (eq.mp a))
          exact peel_all [9,16,24,31,46,64,103,145,153,193,205,224,256] _ (Reuse27.last_25 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b8,b12,b15,b23,b32,b51,b72,b76,b96,b102,b112,b128]) rfl
      ·
        have b96 : plus l z d 96 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 31 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_96) (eq.mp a))
        by_cases h_32 : (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1)
        ·
          have b32 : plus l z d 32 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 31 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_32)
          by_cases h_78 : (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1)
          ·
            have b78 : plus l z d 78 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 13 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_78)
            by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
            ·
              have b14 : plus l z d 14 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_14)
              exact peel_all [29,31] _ (Reuse27.last_24 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
            ·
              have b14 : plus l z d 14 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
              exact peel_all [5,6,9,16,24,28,31,46,58,65,66,103,129,145,153,157,192,205,224,256] _ (Reuse27.last_23 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b23,b29,b32,b33,b51,b64,b72,b76,b78,b96,b102,b112,b128]) rfl
          ·
            have b78 : plus l z d 78 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 13 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_78) (eq.mp a))
            by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
            ·
              have b14 : plus l z d 14 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_14)
              exact peel_all [29,31] _ (Reuse27.last_22 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
            ·
              have b14 : plus l z d 14 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
              exact peel_all [5,6,9,16,28,31,46,58,65,66,103,129,145,153,156,205,224,256] _ (Reuse27.last_21 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b14,b15,b23,b29,b32,b33,b51,b64,b72,b76,b78,b102,b112,b128]) rfl
        ·
          have b32 : plus l z d 32 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 31 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_32) (eq.mp a))
          by_cases h_71 : (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1)
          ·
            have b71 : plus l z d 71 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 71 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 6 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_71)
            by_cases h_7 : (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1)
            ·
              have b7 : plus l z d 7 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_7)
              exact peel_all [15,143] _ (Reuse27.last_20 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b7,b71]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [5,6,9,14,16,24,31,46,58,64,66,103,129,143,145,153,192,205,224,256] _ (Reuse27.last_19 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b7,b8,b12,b15,b23,b29,b32,b33,b51,b64,b71,b72,b76,b96,b102,b112,b128]) rfl
          ·
            have b71 : plus l z d 71 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 71 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 6 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_71) (eq.mp a))
            by_cases h_7 : (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1)
            ·
              have b7 : plus l z d 7 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_7)
              exact peel_all [5,6,9,15,16,24,31,46,58,64,66,103,129,142,145,153,192,205,224,256] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b7,b8,b12,b15,b23,b29,b32,b33,b51,b64,b71,b72,b76,b96,b102,b112,b128]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [5,6,9,16,24,31,46,58,64,66,103,129,142,145,153,192,205,224,256] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b23,b29,b32,b33,b51,b64,b71,b72,b76,b96,b102,b112,b128]) rfl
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
      by_cases h_124 : (∃ i,(z i).2.val=59 ∧ (z i).1≠(z 0).1)
      ·
        have b124 : plus l z d 124 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 124 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 59 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_124)
        by_cases h_60 : (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1)
        ·
          have b60 : plus l z d 60 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 59 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_60)
          exact peel_all [121,249] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b60,b124]) rfl
        ·
          have b60 : plus l z d 60 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 59 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_60) (eq.mp a))
          by_cases h_96 : (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1)
          ·
            have b96 : plus l z d 96 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 31 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_96)
            by_cases h_32 : (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1)
            ·
              have b32 : plus l z d 32 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 31 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_32)
              exact peel_all [65,193] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b32,b96]) rfl
            ·
              have b32 : plus l z d 32 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 31 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_32) (eq.mp a))
              exact peel_all [5,6,9,17,24,31,46,58,64,66,103,120,129,144,153,193,205,224,249,256] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b23,b29,b32,b33,b51,b60,b64,b72,b76,b96,b102,b112,b124,b128]) rfl
          ·
            have b96 : plus l z d 96 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 31 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_96) (eq.mp a))
            by_cases h_32 : (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1)
            ·
              have b32 : plus l z d 32 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 31 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_32)
              exact peel_all [5,6,9,17,24,31,46,58,65,66,103,120,129,144,153,192,205,224,249,256] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b23,b29,b32,b33,b51,b60,b64,b72,b76,b96,b102,b112,b124,b128]) rfl
            ·
              have b32 : plus l z d 32 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 31 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_32) (eq.mp a))
              exact peel_all [5,6,9,17,24,31,46,58,64,66,103,120,144,153,192,205,224,249,256] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b23,b29,b32,b33,b51,b60,b72,b76,b96,b102,b112,b124,b128]) rfl
      ·
        have b124 : plus l z d 124 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 124 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 59 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_124) (eq.mp a))
        by_cases h_60 : (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1)
        ·
          have b60 : plus l z d 60 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 59 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_60)
          by_cases h_78 : (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1)
          ·
            have b78 : plus l z d 78 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 13 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_78)
            by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
            ·
              have b14 : plus l z d 14 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_14)
              exact peel_all [29,31] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
            ·
              have b14 : plus l z d 14 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
              exact peel_all [5,6,9,17,24,28,31,46,58,66,103,121,129,144,153,157,205,224,248,256] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b23,b29,b33,b51,b60,b64,b72,b76,b78,b102,b112,b124,b128]) rfl
          ·
            have b78 : plus l z d 78 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 13 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_78) (eq.mp a))
            by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
            ·
              have b14 : plus l z d 14 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_14)
              exact peel_all [29,31] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
            ·
              have b14 : plus l z d 14 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
              exact peel_all [5,6,9,17,28,31,46,58,66,103,121,129,153,156,205,224,256] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b14,b15,b23,b29,b33,b51,b60,b64,b76,b78,b102,b112,b128]) rfl
        ·
          have b60 : plus l z d 60 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 59 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_60) (eq.mp a))
          by_cases h_74 : (∃ i,(z i).2.val=9 ∧ (z i).1≠(z 0).1)
          ·
            have b74 : plus l z d 74 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 74 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 9 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_74)
            by_cases h_10 : (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1)
            ·
              have b10 : plus l z d 10 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 10 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 9 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_10)
              exact peel_all [5,9,21] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b10]) rfl
            ·
              have b10 : plus l z d 10 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 10 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 9 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_10) (eq.mp a))
              exact peel_all [5,6,9,17,20,24,31,46,58,66,103,120,129,144,149,153,205,224,248,256] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b10,b12,b15,b23,b29,b33,b51,b60,b64,b72,b74,b76,b102,b112,b124,b128]) rfl
          ·
            have b74 : plus l z d 74 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 74 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 9 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_74) (eq.mp a))
            by_cases h_10 : (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1)
            ·
              have b10 : plus l z d 10 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 10 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 9 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_10)
              exact peel_all [5,9,21] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b10]) rfl
            ·
              have b10 : plus l z d 10 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 10 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 9 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_10) (eq.mp a))
              exact peel_all [5,6,9,17,20,31,46,58,66,103,120,129,148,153,205,224,248,256] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b10,b15,b23,b29,b33,b51,b60,b64,b74,b76,b102,b112,b124,b128]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      by_cases h_78 : (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1)
      ·
        have b78 : plus l z d 78 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 13 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_78)
        by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
        ·
          have b14 : plus l z d 14 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_14)
          exact peel_all [29,31] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,16,24,28,31,46,58,66,103,129,144,153,157,205,224,256] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b23,b29,b33,b51,b64,b72,b76,b78,b102,b112,b128]) rfl
      ·
        have b78 : plus l z d 78 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 13 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_78) (eq.mp a))
        by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
        ·
          have b14 : plus l z d 14 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_14)
          exact peel_all [29,31] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [5,6,9,16,28,31,46,58,66,103,129,144,153,156,205,224,256] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b14,b15,b23,b29,b33,b51,b64,b72,b76,b78,b102,b112,b128]) rfl
