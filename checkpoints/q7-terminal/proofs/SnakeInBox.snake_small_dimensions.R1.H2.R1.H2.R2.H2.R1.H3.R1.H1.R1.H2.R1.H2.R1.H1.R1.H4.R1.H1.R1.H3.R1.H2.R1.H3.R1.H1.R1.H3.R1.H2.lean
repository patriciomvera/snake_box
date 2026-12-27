import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 4211067) (leaf 4522433))) (.fork (.fork (leaf 46734412128261) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 16084282273381965851) (leaf 56007327))) (.fork (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 68723570810925))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 442166977231) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (.fork (leaf 141304224768221) (leaf 4506053)) (.fork (leaf 62129454243881) (leaf 118209782161559)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 4587997))) (.fork (.fork (leaf 53418339) (leaf 1228109365533442170262822191216)) (.fork (leaf 136903762043033) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 5 (by decide)),⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 462973264647))) (.fork (.fork (leaf 9328181252) (leaf 792339658304644127970357018656)) (.fork (leaf 54516201) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 95119232770093) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 121510599237829)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 6 (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (.fork (leaf 4292977) (leaf 105014166282395)) (.fork (leaf 141304358904001) (leaf 59930162339885)))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072)) (.fork (leaf 56318661) (leaf 123709890961569))) (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54225993848) (.fork (leaf 135804115935383) (leaf 55794309))) (.fork (.fork (leaf 53332555800657) (leaf 43219853397)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 38118957065) (leaf 4473219))) (.fork (.fork (leaf 120409073868827) (leaf 56728311)) (.fork (leaf 46732801187861) (leaf 4399639))))) :=
  ⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909316427875) (.fork (leaf 114908697043081) (leaf 54860307))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 139105066770555) (leaf 124807926014083)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 99516876496949) (leaf 601)) (.fork (leaf 52828443) (leaf 911196409186092210184163819568))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506095) (.fork (leaf 467537224469) (leaf 67627146567755))) (.fork (.fork (leaf 460020114175) (leaf 673)) (.fork (leaf 69823350956079) (leaf 4571533)))) (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 96211495673899) (leaf 4538837))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 8 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 42817151055) (leaf 35737953542185)) (.fork (leaf 88520954880137) (leaf 53598585)))) (.fork (.fork (.fork (leaf 4506097) (leaf 106113677910161)) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 4243787) (leaf 102815008776219))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 4260137) (leaf 105015642808487)) (.fork (leaf 58384681) (leaf 4489723)))) (.fork (.fork (leaf 4374829) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 42145980485))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 435992208065) (.fork (leaf 822053845287203943693542834244) (leaf 57285435))) (.fork (.fork (leaf 141304224686273) (leaf 16079800114231795843)) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 4587983) (leaf 1242968575382764907675556429942)) (.fork (leaf 476933612333) (leaf 15976165094388424707))))) :=
  ⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 94018647187587))) (.fork (.fork (leaf 139104664330421) (leaf 4571523)) (.fork (leaf 4538779) (leaf 1109271653573455062324326170688)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 55530505183301) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4424185) (leaf 58384741))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 95111044505613) (leaf 4571585))) (.fork (.fork (leaf 49796268086) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799)))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 44964896879) (leaf 96210421899303)) (.fork (leaf 4440533) (leaf 4587973))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66527500754985) (.fork (leaf 55614063) (leaf 31339772813353))) (.fork (.fork (leaf 53565813) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (leaf 107211712913411) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 56548065)) (.fork (leaf 7194383321030331514884) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 732911281978543932467369525284) (leaf 1044890912811712427400822308902))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 1119166711812874212685653246020) (leaf 51407077454)))) (.fork (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (.fork (leaf 623) (leaf 1178595087991454503741959667804)) (.fork (leaf 53205321) (leaf 53330676293661))))) :=
  ⟨⟨⟨(monoC true 11 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 822053845287203943693542834188) (.fork (leaf 141304224751841) (leaf 62125695672361))) (.fork (.fork (leaf 4473321) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (leaf 106115691372719)))) (.fork (.fork (leaf 124802288099427) (.fork (leaf 42686259806) (leaf 4489679))) (.fork (.fork (leaf 58203051) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 647))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (.fork (leaf 57662313) (leaf 4473267)) (.fork (leaf 4530727) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 64328477483107))) (.fork (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384725) (.fork (leaf 140204578660475) (leaf 95115071037453))) (.fork (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 53008689)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 68727060930605))))) :=
  ⟨⟨⟨(endC h 41 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 97318524477487))) (.fork (.fork (leaf 53332690018391) (leaf 4211071)) (.fork (leaf 66527500738601) (leaf 53823291506))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 641) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 53332555767837)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 4432411) (leaf 4374813))) (.fork (.fork (leaf 4456905) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901619) (.fork (leaf 72020360519683) (leaf 130303739076653))) (.fork (.fork (leaf 4588027) (leaf 1158785629363652716749034520660)) (.fork (leaf 4424133) (leaf 52212482138)))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 118208171548823)) (.fork (leaf 95117218521101) (leaf 631))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407711) (.fork (leaf 4506031) (leaf 141303956250817))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 4538777) (leaf 105015642808479)))) (.fork (.fork (leaf 124801482776611) (.fork (leaf 4473335) (leaf 58399683))) (.fork (.fork (leaf 85214097530891) (leaf 16079734143533146123)) (.fork (leaf 119307280507029) (leaf 458543538941))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(incC true 18 37 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 655) (leaf 53959077))) (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 583) (leaf 101716972740661)))) (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 133605897822307))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 58384761))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4555201))) (.fork (.fork (leaf 55530505150469) (leaf 4506001)) (.fork (leaf 57729259741193) (leaf 101716973494325)))) (.fork (.fork (leaf 593) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 4432411) (leaf 4506055)) (.fork (leaf 16079778123998781467) (leaf 136905372803273))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 458812007165) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)))) (.fork (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 35737953558581))) (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))))) :=
  ⟨⟨⟨(incC true 18 37 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 69826572574767) (leaf 56531679)) (.fork (leaf 80814775779332) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 54532587) (.fork (leaf 114912858284177) (leaf 72019286728707))) (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 1119166712108040132263515553860) (leaf 4424165))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 10 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 434515632827) (leaf 35736342732817)) (.fork (leaf 122606352326811) (leaf 35737416605737)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (leaf 4407759))))) :=
  ⟨⟨⟨(monoC true 15 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750395977) (.fork (leaf 58186665) (leaf 141304358985975))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 138005018599603) (leaf 57645927)) (.fork (leaf 40134925950981) (leaf 68725718556749))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4587977))) (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 114909770817677) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)) (.fork (leaf 140204578857083) (leaf 124808194449539))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134705812644067) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (.fork (leaf 134702322458677) (leaf 52822711)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803)))) (.fork (.fork (leaf 105015105675311) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 138001394393243) (leaf 45501833335)) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750412361) (.fork (leaf 136905775440087) (leaf 58006419))) (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 4587989) (leaf 69827243532351)))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 114912455172233) (leaf 4530727))) (.fork (.fork (leaf 106114751766673) (leaf 53332555767885)) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292939) (.fork (leaf 4440557) (leaf 120407194820635))) (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4260161) (leaf 114908697059469)))) (.fork (.fork (leaf 4276521) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)) (.fork (leaf 51944013910) (leaf 454248047345))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 629) (.fork (leaf 436126442177) (leaf 138004616012003))) (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (.fork (leaf 140204578889919) (leaf 15971660945005240323)) (.fork (leaf 136905372803301) (leaf 55958169))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 653) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (.fork (leaf 53332689952847) (leaf 134705544077493)) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4456953))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4555235) (leaf 452368769771)))) (.fork (.fork (leaf 599) (.fork (leaf 911196409186092209084383756336) (leaf 96218475782191))) (.fork (.fork (leaf 53332287332425) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 671) (.fork (leaf 69823350956087) (leaf 4505997))) (.fork (.fork (leaf 54122937) (leaf 1143928535577245169356555534414)) (.fork (leaf 53331750412365) (leaf 473980461859)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4473301) (leaf 57731273269289))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 53582199) (leaf 4456945))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 470758843163) (leaf 136903762026697))) (.fork (.fork (leaf 89620063739907) (leaf 4227357)) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435)))) (.fork (.fork (.fork (leaf 87421577486363) (leaf 125909315919971)) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 54680061) (leaf 132505178595473)) (.fork (leaf 4301323) (leaf 58384669))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 55433817) (leaf 41877512257)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 4391281) (leaf 122606218076311))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 35737416605713))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4506089) (leaf 56351433))) (.fork (.fork (leaf 113811198828687) (leaf 54335955)) (.fork (leaf 4506063) (leaf 62128917192781)))) (.fork (.fork (leaf 476799378221) (.fork (leaf 15976151900248694787) (leaf 136904835915977))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 85221614641283) (leaf 136905641074869))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 40134926016521) (leaf 38655893521))) (.fork (.fork (leaf 4538755) (leaf 132507191861423)) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 48185458718) (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 55024167) (leaf 4276563)) (.fork (leaf 1247920940039705221737177612408) (leaf 140204578398331))))) :=
  ⟨⟨⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (.fork (leaf 14844413698051) (leaf 4424117)) (.fork (leaf 4227441) (leaf 88521357615255)))) (.fork (.fork (.fork (leaf 467805692693) (leaf 66526963769417)) (.fork (leaf 141304358969537) (leaf 26941189365777))) (.fork (.fork (leaf 4456919) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 4342113))) (.fork (.fork (leaf 681) (leaf 96217938927759)) (.fork (leaf 62128917192783) (leaf 124805778268291)))) (.fork (.fork (leaf 475322802985) (.fork (leaf 105015240155183) (leaf 4235779))) (.fork (.fork (leaf 57731139051561) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 66524279119913))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53746059) (.fork (leaf 138005152948451) (leaf 68725987057741))) (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 4473289) (leaf 102814740209691)))) (.fork (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 4358465))) (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 141303956185305))))) :=
  ⟨⟨⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 7 (by decide)),⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506023) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 4440517) (leaf 66528037642343)) (.fork (leaf 42414448713) (leaf 53401953)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 18143888236557) (leaf 16512158879041675419)) (.fork (leaf 4571545) (leaf 56498907))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 62128917192721)) (.fork (leaf 4522487) (leaf 478410187567)))) (.fork (.fork (.fork (leaf 131403384971311) (leaf 66526963769431)) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 44025258081)) (.fork (leaf 35738221977645) (leaf 442032743119))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 57826173) (leaf 134702322065461))) (.fork (.fork (leaf 4456897) (leaf 4243813)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (.fork (leaf 58384765) (leaf 64328208916533)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 13 26 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 463107498759)))) (.fork (.fork (leaf 1104319288916514748262167855166) (.fork (leaf 734096635537178628) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 58384657) (leaf 72020360470531)) (.fork (leaf 138004481400955) (leaf 51272843340))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 24740957921293))) (.fork (.fork (leaf 41743278143) (leaf 53188935)) (.fork (leaf 53328528777233) (leaf 57252663)))) (.fork (.fork (leaf 141304224751857) (.fork (leaf 26941055115281) (leaf 120406925860891))) (.fork (.fork (leaf 119311039013061) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 4456911) (leaf 62127843418185)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462)) (.fork (leaf 54628696190) (leaf 132506789404873))) (.fork (.fork (leaf 4456855) (leaf 55810695)) (.fork (leaf 4473271) (leaf 43354087511))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837))) (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 4407707) (leaf 133606166782051)))) (.fork (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)) (.fork (leaf 4243797) (leaf 140204578791547))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 69825498701903)) (.fork (leaf 432904823479) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (.fork (leaf 26941189365801) (leaf 136905775325399)) (.fork (leaf 62129722662957) (leaf 16404006515675783203))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (.fork (leaf 4292961) (leaf 679)) (.fork (leaf 54155709) (leaf 136905775440055)))) (.fork (.fork (leaf 4571565) (.fork (leaf 4465183) (leaf 96210421899279))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel)),⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42951385169) (.fork (leaf 132504104607917) (leaf 4407683))) (.fork (.fork (leaf 4342045) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 137997233135739) (leaf 72019286777859))) (.fork (.fork (leaf 95118829920301) (leaf 4555259)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))))) :=
  ⟨⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 42280214599) (leaf 4440541))) (.fork (.fork (leaf 53385567) (leaf 53332555735117)) (.fork (leaf 1025081454921766890906921844766) (leaf 138004750229731)))) (.fork (.fork (leaf 4522393) (.fork (leaf 140200686117023) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 4456951) (leaf 478275953455)) (.fork (leaf 140204578824415) (leaf 85214097530899))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16084238292916330507) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 441898509007) (leaf 1238016210762704572061983604852)))) (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 140203773255855))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 8 (by decide)),⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 58384753))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 65427989127267)))) (.fork (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (.fork (leaf 53332690001999) (leaf 40266702889)) (.fork (leaf 139103322218709) (leaf 52642485))))) :=
  ⟨⟨⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 57072417) (leaf 66526963769429))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 4538765)))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 57990033)) (.fork (leaf 76424849481731) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 5218508) (leaf 4489713))) (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 4243741) (leaf 61029808201775)))) (.fork (.fork (leaf 1218209169838954549289179250796) (.fork (leaf 87421577420827) (leaf 127008827564131))) (.fork (.fork (leaf 46574649350) (leaf 4440571)) (.fork (leaf 4555237) (leaf 454113813233))))) :=
  ⟨⟨⟨(monoC true 16 7 (by decide)),⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 625) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 53221707) (leaf 822053844696854088489839919116)) (.fork (leaf 62126769446957) (leaf 16084304263614980227)))) (.fork (.fork (leaf 53332287299657) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 2163392811492445440261135065858036871672676356) (leaf 53331750395921)) (.fork (leaf 58219437) (leaf 53332287348821))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel)),⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 15971647750865510403) (leaf 457335431929))) (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 85221748859011) (leaf 30239724216359)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 58384737) (leaf 138005018534011)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 4440501) (leaf 53025075))) (.fork (.fork (leaf 4260209) (leaf 62125695688749)) (.fork (leaf 4473303) (leaf 1010224360840251973481320742936))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 4366867) (leaf 443777786579))) (.fork (.fork (leaf 53331750412305) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 643)))) (.fork (.fork (leaf 53762445) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (.fork (leaf 53332555702301) (leaf 4465183)) (.fork (leaf 4506057) (leaf 120406926254107))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 4571583))) (.fork (.fork (leaf 47380054034) (leaf 4374849)) (.fork (leaf 125909316690019) (leaf 54843921)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 137997098901595)) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))) (.fork (.fork (leaf 72020360585219) (leaf 141304224768237)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913))))) :=
  ⟨⟨⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 141303419248833) (leaf 99517815234611)))) (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (.fork (leaf 132507057823917) (leaf 56515293)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 7129) (.fork (leaf 135804116066455) (leaf 85218258296859))) (.fork (.fork (leaf 458677773053) (leaf 106115288703129)) (.fork (leaf 657) (leaf 33538661785629)))) (.fork (.fork (.fork (leaf 980510172086854270676569718796) (leaf 473711993635)) (.fork (leaf 138003542139035) (leaf 56924943))) (.fork (.fork (leaf 4489665) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(limitC h true),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 4211067) (leaf 4522433))) (.fork (.fork (leaf 46734412128261) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 16084282273381965851) (leaf 56007327))) (.fork (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 442166977231) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (.fork (leaf 141304224768221) (leaf 4506053)) (.fork (leaf 62129454243881) (leaf 118209782161559)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 4587997))) (.fork (.fork (leaf 53418339) (leaf 1228109365533442170262822191216)) (.fork (leaf 136903762043033) (leaf 1129071441495734758279360872520)))))) (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 462973264647))) (.fork (.fork (leaf 9328181252) (leaf 792339658304644127970357018656)) (.fork (leaf 54516201) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 95119232770093) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 121510599237829)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (.fork (leaf 4292977) (leaf 105014166282395)) (.fork (leaf 141304358904001) (leaf 59930162339885)))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072)) (.fork (leaf 56318661) (leaf 123709890961569))) (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54225993848) (.fork (leaf 135804115935383) (leaf 55794309))) (.fork (.fork (leaf 53332555800657) (leaf 43219853397)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 38118957065) (leaf 4473219))) (.fork (.fork (leaf 120409073868827) (leaf 56728311)) (.fork (leaf 46732801187861) (leaf 4399639))))) (.fork (.fork (.fork (leaf 125909316427875) (.fork (leaf 114908697043081) (leaf 54860307))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 139105066770555) (leaf 124807926014083)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 99516876496949) (leaf 601)) (.fork (leaf 52828443) (leaf 911196409186092210184163819568)))))) (.fork (.fork (.fork (.fork (leaf 4506095) (.fork (leaf 467537224469) (leaf 67627146567755))) (.fork (.fork (leaf 460020114175) (leaf 673)) (.fork (leaf 69823350956079) (leaf 4571533)))) (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 96211495673899) (leaf 4538837))))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 42817151055) (leaf 35737953542185)) (.fork (leaf 88520954880137) (leaf 53598585)))) (.fork (.fork (.fork (leaf 4506097) (leaf 106113677910161)) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 4243787) (leaf 102815008776219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 4260137) (leaf 105015642808487)) (.fork (leaf 58384681) (leaf 4489723)))) (.fork (.fork (leaf 4374829) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 42145980485))))) (.fork (.fork (.fork (leaf 435992208065) (.fork (leaf 822053845287203943693542834244) (leaf 57285435))) (.fork (.fork (leaf 141304224686273) (leaf 16079800114231795843)) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 4587983) (leaf 1242968575382764907675556429942)) (.fork (leaf 476933612333) (leaf 15976165094388424707)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 94018647187587))) (.fork (.fork (leaf 139104664330421) (leaf 4571523)) (.fork (leaf 4538779) (leaf 1109271653573455062324326170688)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 55530505183301) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4424185) (leaf 58384741))))) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 95111044505613) (leaf 4571585))) (.fork (.fork (leaf 49796268086) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799)))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 44964896879) (leaf 96210421899303)) (.fork (leaf 4440533) (leaf 4587973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500754985) (.fork (leaf 55614063) (leaf 31339772813353))) (.fork (.fork (leaf 53565813) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (leaf 107211712913411) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 56548065)) (.fork (leaf 7194383321030331514884) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 732911281978543932467369525284) (leaf 1044890912811712427400822308902))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 1119166711812874212685653246020) (leaf 51407077454)))) (.fork (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (.fork (leaf 623) (leaf 1178595087991454503741959667804)) (.fork (leaf 53205321) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (.fork (leaf 141304224751841) (leaf 62125695672361))) (.fork (.fork (leaf 4473321) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (leaf 106115691372719)))) (.fork (.fork (leaf 124802288099427) (.fork (leaf 42686259806) (leaf 4489679))) (.fork (.fork (leaf 58203051) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 647))))) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (.fork (leaf 57662313) (leaf 4473267)) (.fork (leaf 4530727) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 64328477483107))) (.fork (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58384725) (.fork (leaf 140204578660475) (leaf 95115071037453))) (.fork (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 53008689)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 97318524477487))) (.fork (.fork (leaf 53332690018391) (leaf 4211071)) (.fork (leaf 66527500738601) (leaf 53823291506)))))) (.fork (.fork (.fork (.fork (leaf 641) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 53332555767837)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 4432411) (leaf 4374813))) (.fork (.fork (leaf 4456905) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219))))) (.fork (.fork (.fork (leaf 137997098901619) (.fork (leaf 72020360519683) (leaf 130303739076653))) (.fork (.fork (leaf 4588027) (leaf 1158785629363652716749034520660)) (.fork (leaf 4424133) (leaf 52212482138)))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 118208171548823)) (.fork (leaf 95117218521101) (leaf 631))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (.fork (leaf 4506031) (leaf 141303956250817))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 4538777) (leaf 105015642808479)))) (.fork (.fork (leaf 124801482776611) (.fork (leaf 4473335) (leaf 58399683))) (.fork (.fork (leaf 85214097530891) (leaf 16079734143533146123)) (.fork (leaf 119307280507029) (leaf 458543538941))))) (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 655) (leaf 53959077))) (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 583) (leaf 101716972740661)))) (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 133605897822307))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 58384761)))))) (.fork (.fork (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4555201))) (.fork (.fork (leaf 55530505150469) (leaf 4506001)) (.fork (leaf 57729259741193) (leaf 101716973494325)))) (.fork (.fork (leaf 593) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 4432411) (leaf 4506055)) (.fork (leaf 16079778123998781467) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 458812007165) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)))) (.fork (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 35737953558581))) (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 69826572574767) (leaf 56531679)) (.fork (leaf 80814775779332) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 54532587) (.fork (leaf 114912858284177) (leaf 72019286728707))) (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 1119166712108040132263515553860) (leaf 4424165))))) (.fork (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 434515632827) (leaf 35736342732817)) (.fork (leaf 122606352326811) (leaf 35737416605737)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 53331750395977) (.fork (leaf 58186665) (leaf 141304358985975))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 138005018599603) (leaf 57645927)) (.fork (leaf 40134925950981) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4587977))) (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 114909770817677) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)) (.fork (leaf 140204578857083) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (.fork (leaf 134702322458677) (leaf 52822711)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803)))) (.fork (.fork (leaf 105015105675311) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 138001394393243) (leaf 45501833335)) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))))) (.fork (.fork (.fork (leaf 53331750412361) (.fork (leaf 136905775440087) (leaf 58006419))) (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 4587989) (leaf 69827243532351)))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 114912455172233) (leaf 4530727))) (.fork (.fork (leaf 106114751766673) (leaf 53332555767885)) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (.fork (leaf 4440557) (leaf 120407194820635))) (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4260161) (leaf 114908697059469)))) (.fork (.fork (leaf 4276521) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)) (.fork (leaf 51944013910) (leaf 454248047345))))) (.fork (.fork (.fork (leaf 629) (.fork (leaf 436126442177) (leaf 138004616012003))) (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (.fork (leaf 140204578889919) (leaf 15971660945005240323)) (.fork (leaf 136905372803301) (leaf 55958169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 653) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (.fork (leaf 53332689952847) (leaf 134705544077493)) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4456953))))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4555235) (leaf 452368769771)))) (.fork (.fork (leaf 599) (.fork (leaf 911196409186092209084383756336) (leaf 96218475782191))) (.fork (.fork (leaf 53332287332425) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296)))))) (.fork (.fork (.fork (.fork (leaf 671) (.fork (leaf 69823350956087) (leaf 4505997))) (.fork (.fork (leaf 54122937) (leaf 1143928535577245169356555534414)) (.fork (leaf 53331750412365) (leaf 473980461859)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4473301) (leaf 57731273269289))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 53582199) (leaf 4456945))))) (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 470758843163) (leaf 136903762026697))) (.fork (.fork (leaf 89620063739907) (leaf 4227357)) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435)))) (.fork (.fork (.fork (leaf 87421577486363) (leaf 125909315919971)) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 54680061) (leaf 132505178595473)) (.fork (leaf 4301323) (leaf 58384669))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 55433817) (leaf 41877512257)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 4391281) (leaf 122606218076311))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4506089) (leaf 56351433))) (.fork (.fork (leaf 113811198828687) (leaf 54335955)) (.fork (leaf 4506063) (leaf 62128917192781)))) (.fork (.fork (leaf 476799378221) (.fork (leaf 15976151900248694787) (leaf 136904835915977))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 85221614641283) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 40134926016521) (leaf 38655893521))) (.fork (.fork (leaf 4538755) (leaf 132507191861423)) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 48185458718) (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 55024167) (leaf 4276563)) (.fork (leaf 1247920940039705221737177612408) (leaf 140204578398331))))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (.fork (leaf 14844413698051) (leaf 4424117)) (.fork (leaf 4227441) (leaf 88521357615255)))) (.fork (.fork (.fork (leaf 467805692693) (leaf 66526963769417)) (.fork (leaf 141304358969537) (leaf 26941189365777))) (.fork (.fork (leaf 4456919) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 4342113))) (.fork (.fork (leaf 681) (leaf 96217938927759)) (.fork (leaf 62128917192783) (leaf 124805778268291)))) (.fork (.fork (leaf 475322802985) (.fork (leaf 105015240155183) (leaf 4235779))) (.fork (.fork (leaf 57731139051561) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 66524279119913))))) (.fork (.fork (.fork (leaf 53746059) (.fork (leaf 138005152948451) (leaf 68725987057741))) (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 4473289) (leaf 102814740209691)))) (.fork (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 4358465))) (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 141303956185305)))))) (.fork (.fork (.fork (.fork (leaf 4506023) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 4440517) (leaf 66528037642343)) (.fork (leaf 42414448713) (leaf 53401953)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 18143888236557) (leaf 16512158879041675419)) (.fork (leaf 4571545) (leaf 56498907))))) (.fork (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 62128917192721)) (.fork (leaf 4522487) (leaf 478410187567)))) (.fork (.fork (.fork (leaf 131403384971311) (leaf 66526963769431)) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 44025258081)) (.fork (leaf 35738221977645) (leaf 442032743119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 57826173) (leaf 134702322065461))) (.fork (.fork (leaf 4456897) (leaf 4243813)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (.fork (leaf 58384765) (leaf 64328208916533)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))))) (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 463107498759)))) (.fork (.fork (leaf 1104319288916514748262167855166) (.fork (leaf 734096635537178628) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 58384657) (leaf 72020360470531)) (.fork (leaf 138004481400955) (leaf 51272843340)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 24740957921293))) (.fork (.fork (leaf 41743278143) (leaf 53188935)) (.fork (leaf 53328528777233) (leaf 57252663)))) (.fork (.fork (leaf 141304224751857) (.fork (leaf 26941055115281) (leaf 120406925860891))) (.fork (.fork (leaf 119311039013061) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))))) (.fork (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 4456911) (leaf 62127843418185)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462)) (.fork (leaf 54628696190) (leaf 132506789404873))) (.fork (.fork (leaf 4456855) (leaf 55810695)) (.fork (leaf 4473271) (leaf 43354087511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837))) (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 4407707) (leaf 133606166782051)))) (.fork (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)) (.fork (leaf 4243797) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 69825498701903)) (.fork (leaf 432904823479) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (.fork (leaf 26941189365801) (leaf 136905775325399)) (.fork (leaf 62129722662957) (leaf 16404006515675783203)))))) (.fork (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (.fork (leaf 4292961) (leaf 679)) (.fork (leaf 54155709) (leaf 136905775440055)))) (.fork (.fork (leaf 4571565) (.fork (leaf 4465183) (leaf 96210421899279))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (leaf 42951385169) (.fork (leaf 132504104607917) (leaf 4407683))) (.fork (.fork (leaf 4342045) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 137997233135739) (leaf 72019286777859))) (.fork (.fork (leaf 95118829920301) (leaf 4555259)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 42280214599) (leaf 4440541))) (.fork (.fork (leaf 53385567) (leaf 53332555735117)) (.fork (leaf 1025081454921766890906921844766) (leaf 138004750229731)))) (.fork (.fork (leaf 4522393) (.fork (leaf 140200686117023) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 4456951) (leaf 478275953455)) (.fork (leaf 140204578824415) (leaf 85214097530899))))) (.fork (.fork (.fork (leaf 16084238292916330507) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 441898509007) (leaf 1238016210762704572061983604852)))) (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 140203773255855))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))))) (.fork (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 58384753))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 65427989127267)))) (.fork (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (.fork (leaf 53332690001999) (leaf 40266702889)) (.fork (leaf 139103322218709) (leaf 52642485))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 57072417) (leaf 66526963769429))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 4538765)))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 57990033)) (.fork (leaf 76424849481731) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 5218508) (leaf 4489713))) (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 4243741) (leaf 61029808201775)))) (.fork (.fork (leaf 1218209169838954549289179250796) (.fork (leaf 87421577420827) (leaf 127008827564131))) (.fork (.fork (leaf 46574649350) (leaf 4440571)) (.fork (leaf 4555237) (leaf 454113813233))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 625) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 53221707) (leaf 822053844696854088489839919116)) (.fork (leaf 62126769446957) (leaf 16084304263614980227)))) (.fork (.fork (leaf 53332287299657) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 2163392811492445440261135065858036871672676356) (leaf 53331750395921)) (.fork (leaf 58219437) (leaf 53332287348821)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 15971647750865510403) (leaf 457335431929))) (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 85221748859011) (leaf 30239724216359)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 58384737) (leaf 138005018534011)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 4440501) (leaf 53025075))) (.fork (.fork (leaf 4260209) (leaf 62125695688749)) (.fork (leaf 4473303) (leaf 1010224360840251973481320742936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 4366867) (leaf 443777786579))) (.fork (.fork (leaf 53331750412305) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 643)))) (.fork (.fork (leaf 53762445) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (.fork (leaf 53332555702301) (leaf 4465183)) (.fork (leaf 4506057) (leaf 120406926254107))))) (.fork (.fork (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 4571583))) (.fork (.fork (leaf 47380054034) (leaf 4374849)) (.fork (leaf 125909316690019) (leaf 54843921)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 137997098901595)) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))) (.fork (.fork (leaf 72020360585219) (leaf 141304224768237)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))))) (.fork (.fork (.fork (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 141303419248833) (leaf 99517815234611)))) (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (.fork (leaf 132507057823917) (leaf 56515293)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 7129) (.fork (leaf 135804116066455) (leaf 85218258296859))) (.fork (.fork (leaf 458677773053) (leaf 106115288703129)) (.fork (leaf 657) (leaf 33538661785629)))) (.fork (.fork (.fork (leaf 980510172086854270676569718796) (leaf 473711993635)) (.fork (leaf 138003542139035) (leaf 56924943))) (.fork (.fork (leaf 4489665) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,7965368879938465385969192999,8151543455005983469011308601,14183886583664701,35850991769168171140677772672231096289693785,7824188272165554867971133543,3961659608259595000986059673705,7850784640197076709814669418,127596536630518583411,116292382422731106390132,8451416384296620163979120759,8448998237509485726276882554,38133178422389894449331625460338814,8451416384296690532723298432,559878120757257931113495510918467744,35851022341412074193742849459793482737619110,147384471729,122368679916897112249,8151540208379026496130224314,8313575523995877288760840388,3822993396831870252159535780037,3922040688347417082706274947270,4476666848432160529054060122311,4476666847251496850742610890952,4476647504438383016675815592137,36775956682,38923702475,40534511820,43219194061,44830003406,45366939855,49125494992,51273240785,51810177234,52884050131,53420986580,53957923029,54494859478,55568732375,56105668824,56642605273,57179541722,58253414619,59327287516,59864223965,60401160414,62548906207,64159715552,64696652001,66307461346,66844397795,170744811748,8653571245969781760964746436682851122103324901,7959673704428847937534136550,1901354979560,1907260625129,127989809984170758379,15624128417435894,15575371702440183,1038482444534174224814330,8451416384314775299976958230,303476245283290184458277147,7824191961514369609881456924,14334971185565981,1761687081248,534384122154074030099481116688617764,120540664102,146312696103,125911208232,148996395305,145238757676,149531693358,7824196683880852479526670639,54766539057,36347989616469660874584916725633332,65232467945002765578979249066297,64115557366208791591405985304891,2232397228512759339607511439970449855156540,4375833734901534249155238136749314117950,146526066145070976717720180980714884182208438309190,121467608145554379084,117432083801528930649,121503834853592469879,1344012992422486294958008871585589908982561201649193347,244597424051107799771622916636940865925,252573684006177816238196290913606439302,300707184746433506198922790247598791348447187351,8153984033592630577723019674,4482700129461215894136961126892461298076,149533921693,8560440773122258826367439266,63878578895476778484060454490532,148461097381,146850484646,1840079802791,959924146214113622600290729,4448938678313297786468743303790164283824,4463560186266931861070685181453248074161,3644632100508856551023087980978,328339924373105307060460657119346495923,144701428148,15324652449206712,1797660381627,1803565961660,15320253865824701,1031704150026294503215552,1798198038981,311057201673539447808240220712296157644,150605697485,126769088193474859471,1846523040209,1852427899347,121503641340619854292,1834710438357,15126698479161816,15478992077165019,1028742545615871454319070,1022249291701925692150240,15223485031092705,14682447462109668,145239020005,337644682622688423273093138116352283110,121467801659600867815,15474204284391912,15421421283807721,125940452402005905902,148459786735,123125328636371276272,15131114779873777,69235813989854400959545846600179,119089606531404501492,126764729727234609653,38682501290526603175637321275183071092642299,4721985020816235739213540194724495856127]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 17529217416526084990159689450746493676656272218067036159216032710456877354618669282183489300369493527007555269340127734023681397987206504736684994433395964859750403471312016418713398967415068777398251064703170260229835351265693491880565661058614375312880794864094417948262723547178400400254784722617381241961100647434734696003553559403224613882542147608777965715401398108660404191377016650329085856383135616800159194057610526458544351052142166176967360990451665739571091756779011980651632030559917470167094360335444709054968998227281559367861195561803133684288515303375886474632435675232171119357570423144109094083550207775944827131760630402585652283893015149702795079515195273051492480648646354507302272356971169655675158713854944651722617942229964808975149155875342909497338397600904414134931076939837185495581168318279066730681387280355976283037317492959457851371498506889303847895460436251348142918180019030942310832790023713397108417170807788700985299181860758026098733298120681358488209005777877923976655812964568076545614359832089239117947919554593594440466043886065075699255430111913828592369520677197497598816373188624542641556504447567910513694818031775479423804340691142831381313121497957935751399056851693422192853790244991980711633148272105879177784464005042048553817586969296855637865553980355129022418576256468925517447056628369032061795742439950790802533623522671247485177457110889492516150665986779549303695577725904537786814671674625063543870956494193374535150266208992014319777188079462591705280140517086294280801933674282832463796070232462596352458716073384314982620368836878437128917927285810371202518973992117939583132267963656142737671603351094778619119165051887338951010959701993834775597897408416579026007010662388258828886710911073386527773090725445502860730303370186742727907627025447504712258874564959562561849340915441487260802489411785940387231674549111972846936818501919788994681350521477532520304956667333367976112831869870425976874231093356654099854258964083280405777091332427309217589129105319990006398166785665261383151939017048468738304539610652113239792147295839523142807360426018336535609509515628898866697431572755760862648642631656304270094539408074628764998172214610061356621251161028038900462265795751406953759374285943040228460352406974394199410898998632220199534394313795926147808568606762438322101564277632399062135690416226686886084532256225401570102606983769455686660910012638223602430048099572962072021554053153619312123426536117237294342050150138948073176685881937121315663491842159291524207022690579262292083358209216731551086089963077187619155280426579062679082379496184280625012308835275140161899094741515969308930355537693300693805118645316974775927189064400532850600861864534562759465264702974551907843208901660949091938446843005540213711126883311782694340038951460219377987833572264154085850355054521477983579013502605090148063400203609028222637152332910282939395913927439064487540563678659740627862109380756470655435598980722129422646877942959324785263827758804830808385106315562137525032597928552368721261870693341802150389800912995785132769476136507909557696413212869398217712467176617558689442256616099614562308404140066236720745784333915791409463374672526893641417587019571001258967291875346988334711938834377976406349655330847917906386679235252665409289511220789491908079125958)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32129357318943664109058115315831296,147386503681,3268289863133344097525284803074,70581075010332554258768285504006,567179788214572678761046820105851410,147386044947,123954087878666981910,15025548778312215,3486193907448872446047302980124,300614932835631772097724015538025609259248620075,147386438188,122296565148254540336,127161046494980149810,1051739115552189626389043,8398524109233535368553402932,8345329897430965788102201909,126372767029025149494,36696546927986850750328706938451930483102264,128386126751916298827,8451413137669663191098036814,1041729071504341245629011,121503834854666342997,126764681347112178262,123918058929422537304,4971874301383395579727426818649,124314230557874655834,8451413137669733559842214492,244591987919667144500475095206665294429,121936281575574475358,150607008351,127161042247548441184,3367337155829698736964179202657,68800059097207241285037682954851,297762730957926503398663511738413781615,69235813985132034476676201386609,8533844405090736984523903605,1870148244086,41945271053836209382297112546185848,15122317612913273,70581075010332608579074835452543,15623750214062722,271179793743935201531046476141237637770,14981562944295564,35536663516926800410117125085893261,69235813991036703948119510979218,4736615763168766612058005986942802563733,120540926615,536111811079938236053994365819916953,133427139226,36347989611633514874268630997832348,135576195741,69235815202176403069772645077663,69235818830280045900932190638754,147387617966,200237143608161020100471015685572772423222267712181,14590089022247606,303082401606292808860307489078749958840,297767761025218769955777777254577214139,15623756119839420,121900248380509000381,4446932103659464068746516370111,124300333760,334986226591506927531424716490396046018,46710264515,148457951940,127596536656289436362,249914985150582943811691784691282252492,65232436795388000855261361050318,297767842154864438117377160818364814033,1038482426519775446143727,36347989618887512621907166960292593,244597423605445758851427121000583959282,24015571421208787734643801228251894,1798197318391,1804102898424,122296560900822831865,576495316749756603471949587488772883,14179337922351893,1845984662319,1038482372476579113145136,1614323379843377491646106243889,196739374185455023465907422772568724274,1845986104115,1857798705972,140938351416,128948259919711522189964892097430557498,117432079554097222459,271180036934751020713509114522490377028,1031694024579704590013255,11169720492843011442386303647943664344496983828784205117428806554453,300707315805657138352263546085163926966302249814,36843219267795362675362925625846765180785509,35977519652858941497703613162492122009539432,30506011840789485154589468643824491,212692057483966287548131021742082003822,8451637450077511537241461618,14836409692427123,200236474558579816371931846038268112725506325451641,69927251863552292394157164565371,311059554541992192645243296406311113600,37484250259842012506902998250787715,4437086614293784211702045217668,35977503702122992078713138316807398645404555,7879807271583125421563155347,4991683760158820886944415486868,779403795297238615478637024816622929054823197063350273984609315577500111778,187405197771243785835090855,300704310040997758110783451658915207770596807592,111273696887662824231849,528804518394070457667256118086308782,14183886561088436,7882216121156992407890400191,2480175192538430849621348104074569748986096515126213,64096495023885108221933311333318,35847201475538190453070319555085616336180167,128386078372599272393,2480175192581986992587228227397881698737362846192593,69236451098485560043946663580652,67037232481264139153659410846703,66819355034349912225277164983280,302666557823796485558236297393226702803964105715,303647790612531832976463868997223230710227244020,304629023401267180394691440601219758616490382325,305610256190002527812919012205216286522753520630,306591488978737875231146583809212814429016658935,307572721767473222649374155413209342335279797240,110094114126036355355641,300704440709426655751153421594764461569590006779,15276268031677436,295711812382098777617656098763691770270237955071]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4449655055121289727577704482743425390986636594238599754632199955635949992342005812879412595623958654117841214786631055506514225946644341899738342150421221227928610846465988039138800100894037889839645448377444649645917778610683104712093064366887087544240457958802174182730739832878856629621919628004425863978627749216488677044212048782417545059213434472833492913450543380606429390180250886232501974129244609901297515632247382229668966827999953722541996120961222563587409217586222615211770491718473545477124366072650168039214614459839743142490267082582957015664568059216306706938250220737741380126941636008629518082546676990119728027893705448446595173047807214324052129184072302606805145912209578317084970583667577986866941504314736013356454518414170035552467696520738534840906974865329350353161125916932304951703063506090633965845954399269631938584982326787044917722662430135411215493566875059945991659658039723344400303004788530233462637937193689394038428928631409879067387743683807437077349782896863439538986826765193305844020518808906060042771196747335658308656197775202223063406094207274310618318354791127082472780728614975228640454493699528911178351938946437439243811374080201037340202979617549388063468328199882212164796052894592966945418819702650726650909989207611372826862739346308261735142407992790024732268101305276117856831846075669705732149969843398891257695657101514770149145035732182700540393514030664440463662014600691171221271643760047591112300332149277693637351922886675728092379648333702646254822935411628698083543926711286527425014477049388573690069823719896973323285936821653387842981892353854470936226793593376375560007722441932237158280854225153577476281210647203776454416590561898393625461507123144128539175073453327922749840994083925338073046038527163214881957154782180694109165902495599401863263069357237506476770087951487404105793747382844491279653670261313709063040078997690893794569068761126724843866102351962602073631019328527070089741942784654608449239167282750966120558590991942310180922263673921228482161224000850705765084873924114796528195110067377184196491327340104429933936741329840239416118344256328192186107772741427210406458278311325866329714417613429495899594331859114007430578403509706675583708161126414126253588302961583027680842242187387868670814984835970056622877357634418386102428564722802235291194342489402980279724436216152631792961637105185092272033425908355518240292891723964191731940215336278247600721666346278717460356039860733937679617302304663527828476816003648166888987640327465712484721031772740766293826554413315982594546096850120981124097993834279617265165262504106289994702908718987812141610341857986613609205444206694770164805408134871571636923831560709620235320727261685870512324344666903682170871382571844475538174864797570591509141472260362660583422182305276643502391235933635453501968297897504452041392202836931545313669841604549394227804498830798579081723070949608166524913406642939529695598109989504615294269517807506286389576713770116552467878252343671627653258330683743541231233589313435404846907783855013667117377705879085396707224411078486147353585421532518639503634690081779685565114305052308084713858027596778416213040850317750166038105166262832615555955009638477519228908040736842001553184807502523173220431180591707986458825204067897565663858255022221805867686214619262222050357092497706729394041668378)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4575714142308998702820921644063,5358039045545741793034449818657,147385455651,559878120757249813249022404493906987,2480178047120928547472870467293132547478901942752320,901786921199343201831191167969150491963799708257117481109291111498,4338039321449963725856814863435,4337971620718603565688125330508,274454940333379726998606931,37971137029051781328765050830296155,4833217761362263787724288037980,148459983965,123918058931033347167,4912455596463784758257938601056,36348613544293647100473241506714722,303467979844908465599124583,1535223380142029082566175331432,69235813991036703948121926898793,8451637449356935600889205866,150883199098559647361244460374883931243,4437010450196026847613479064684,2931588308253025844315112641646,36347989611633514874268630997570671,29857420400348812579478538015904880,27585869709377320450984302746440819,30506536735829361033118351235912820,40891873363221060489675868710016118,37970849813664483375029323816408183,244591987919674399236038446894653281400,36348603640773775629367404450026617,36997363477330665144080504037938298,24015403004543931401038843736167547,36348613544294975356118540873143421,25962752096817538778953089885312126,36348613544294089912409603643020415,38620193939783666787487944146785409,3961659608259324778411347678338,4912437462133768681051288769667,4516285764802221305012859180164,2693854246634682870958395888775,3644650234838908665829292250249,3248480404358026903089244673162,3486193907448908483640414966923,3486193907448872446047302980748,3644650234838872628229737813133,3644650234838908665822849799310,3307908780684086572791647114383,3486193907448908483642562450577,3486193907448908483642564023442,3486156430305742534773857850515,4991683760158784831759117456532,4991683760158820886948710454421,288462110706147077643479683010251003030,3723878398533908756920509666455,4516285765982939033117445461144,4516285765982939033117443495065,4516266421989107470946063881370,4516285765982939033116906624155,4516285765982812925730270483612,4635142517454610866996138087581,4635142516864261006841076126878,4991675297235325671585865274527,4635142517454556817199781778592,3723878398533872701730916668577,4338039321449963725856814339234,4833217762395335503453114078371,3961620920271913868842934473893,3961659608259595000986596545702,3961659608259595000986596676775,4575714140242945341170752361640,4575714142308998702820923479209,4912455596463820795857493038250,4912455596463820787054957565099,4912455596463820795857494086828,4912455596463820795851050587309,29856974738307892383682901658997934,17886482683724484462611117558742764188945847471,24443010694355593273983278281930270071191999664,730412856225306387077338045930793050956315159362114737,24442929023264137740714336674593275479185659058,1762224018614,1774036620471,1810011362488,1810548298937,1834173502650,1881960846523,1894310384828,5486784809631421341623958738109,44785719597174923942692205560665278,44461201043516497215909049540089023,44947978874004137306083783570953408,44461379309302662587322272380753089,44785977091124784314196519618745538,43812421430149504133847051557016771,44786076203709068153779755927016644,45435113311025921607346067968169157,44461557650050641426996599906440390,4736716620114328340358944851130610750663,342953480047288922475410613373931754696,352258076017783333585737262795894166729,578212002633638396551788109022762186,38803245693227757678421519636638503999542475,2918428407213271075427887035313955492238540,146312172749,146312959182,5397653126802873961831221794000,44217812128272677170821682524656850,44217990394058842542234905365320916,44218069622222537542325996582737110,44218168734806821381909232891008216,7883151592712914041070687454,139865724127,139865789664,139866051809,346276550036751212157670131024632616163,2836760639152245844196677129530331121489125,42269789607494636109080268566762727,138792113384,343625801717446971383782336996761867498,43893293574614250444038526504080620,43893333193531506056603218662593774,43893650181148394655126076870431984,150606681329,150606943474,5556109451831402637018309694708,45515886342906384077954306606961910,45516064608692549449367529447625976,142549751033,144159577338,144160363771,356910374003030539140900587506875372797,43567685481380364176538565123380479,147387094272,147387553025,5437267208060006130627993769219,148458673412,148458935557,148459656454,148459721991,148460836104,148461032713,5476881289317138299424765744395,44867027501375695995801217406473485,44867086978116139380684467528078607,45029286778204909359192795416761617,45029346254945352744076045538366739,45029465118952888198867122942448917,140939728150,4482841781572202090898263411151802995991,126332283006326478104,69235813992955435547764557419803,20449310455425031662874550705300616346983806254073353501,20449311916926668993777793427539107489993609066026472735,123125328637445149985,1372731826972375538959452202375223588527733969454718453796672805,36962998660951939142250800645802330245305640,124314472455802131753,127989809983096886570,8615846824533484254498002219,118693294010553799980,119053577582696928558,123125280256248845616,166441856444659980896830940301525792470779973077635333985587,36843219267795729181776880734129774940722487,36843219267795768795858137866298572786439483,20581011483220649982994585236304082756965745865315685693,554523564621892117937061686239761727,554523564621893003380777224298435905,20581013675473105979349449319661819471480450083245364547,37202557447264359055945085551459665806038342,20712714703268724299469483850665285881462389694487696712,124710789224084608329,125539504332078912843,1390408488780129760895069715437178295780592203593857910018512207,125539552713275217233,4586521565253371375722615702271308928340,127125013299914675542,127989761602974455127,8533633080181671171888518489,121467801658526995803,119053577583770801501,119089610778836276575,120710959421247788384,4391782442639703435405962617536236328289,7991968198422224904444122467,4453598765664926688139461968050586981733,20179921359580823556425601452114926420434330598911350119,298786750894781312776087301023970678516867601771,3049092192575986951805936803254530428999021,2940201835161286643497656928876364601333103,2967424424514961720574726897470906058249586,2989202495997901782236382872346539223782773,3010980567480841843898038847222172389315960,3021869603222311874728866834659988972082555,116589481824094393725,4476666850645769824497083454847,4476666850645913948481252332929,4476665639506340921022762554755,368212706992155906232803714149001893253,961889436930902973355401,372865004977403111787967038859983099276,367548092994263448296351810618861720975,27422946894268903300566948704785809,38620203875945421084112486671422867,40080557174451331428278888808519060,36348613544294975410179332346221974,36186334530543126292342419812619672,36348613544294975356125141701498266,36348613544294975410179333151954332,34238985495088146722386423364818334,25962128096456232452716146101065120,25962752021863695240988312292726178,25962752021863695186934120842270116,25962752021862809743218582783792550,25962752021863695240988311486993832,26773998937976510772478590708946345,36835133924361464179372770690438571,40729594281769365617581106337093037,40729594281769217737377141439010222,32940752769725387986456499514873264,3049100169323353699370675084865398802060722,38803229741518084215638617454737763683702196,2967429742643968674291387691840130201851319,2967429742644047912125308513112351477241274,2967432401262328468139465179081774431311293,2836744687442572381413774947629590805648832,212681753306747125441132805437084669379,64571126554218657544724111562184,64571128972070332802779479938509,679505462517446595067494174408771944686147644592068050,82946730465779178694720296834473579252637996520915,220668399459952862018772237913366631893,2447661063330048512720323292452462393123468067575256,19721992341941682805469672339437155862548673281162057182,528804409455347000391673335494317539,1048517491344462476842469,69909253375505328485190044751335,8533844406189608695457748457,69691375927705657841269740213739,1051738321682768973370867,568949567110239497726448377653204469,8478009210553279853588747768,528804597647620858738891322686543355,69909257002875334939249959605757,8615847119681389467405227518,35537307324328440208602876274218495]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4918913934445605297798325738513496708900156265181034182566125740332952076177222074737806126961565602744605636388072837504043195192912311070049540515085686864242634004083655793991560694242968031008642001770118119383851412929101481434942869831643475652337786769360810409640914146901599676527860231247277645028199314801464371406383969434647418698611244847620008365612739385819031603888581146332614748023557973181577207499752765103390443250611252526432665643576254482327871275387764534357667040889613885683958882053558364964899827510572021578202210140417636852226483424479693621911645630236159496798702600883559634784357105242302086757299128261300246155072375643467248023640536570260646673995548423317949524014581218915035069649280769141786419418053521308767651929796722858426698657216155800473221048681040157003455232570558153005569567134649160554555453337306121598705942894598210304616544923004954665669914921578477444669885657959149802013623831450516278642174419430177147139178998305885416617333137633906290861748026771896348358500297763863821369989191509324334393009204075075871481169981246622590131351913498685618955102102717943856797391463688358649445451390433554131146970386370665100622253885568423517020083282017529966696618392085786838479400776100085836012857158157091248178720120641760275146844673763031975932771176787990052916594398427826865591702229559167893454768562782948839465602463655819066039507615523552064476700902649783404141225558974442671103272162558924991780844349375495874344232931776921899110667909756633309534529226809538294655102972597789098726951567850953071480919927596195744159246152630666893167528107835349706343514129564308171487808444802247444896575233045441675952275109234370793418572981756514532797946490519071109311620909035314064520631339685079291833362546239232186778392324655020056737088397370749226378567172732596624372841095580798546409483830102701365004441754296376650730475698240447189869321866195231716823596432136864032796317024957611442942646626423824436479807018683733780176761108201865350376764410313118820578300700009697240058383749584042507064105740717353815402891523670911295445979502032026592798217265186270014279484806897530286425151019986877144827043119555726496644881613108423655022852096358226830958942025520835209926278697744384966376809212393493615553736740888726700251567474766469129268517098769474647016030851077749965838907675723305834750129496954248104716428648069598842051406685637554928588066200031329433863459763876805239990331837124501766914836285378093699102194778732428130947573742989732933363136803068794848534674182075004914649679181642572965321062283448526506842091391194882634911829586575743890696655489436791537293888077016072347956783257874537442885568852160383879104557034713403780294811817847962668611236020459104958310029185380005700050173298933057314281931252930242411878182746508683597198366483831236781137951803789351737511254001621511695991207716447149816896868694752025174809040865180358679172409937710659411788384703845080285934535756624771342398996415834238958504015828272037058506739901062581730712915968408875211319687572244028262264646471473028006211852311217402147340283337257484291202190871193898076529223105335324356453982385435870809075759797598018368521177916175437208592198074888960570230295940156989928496463296363041465746721916444179396983106116791993025449247766063578909130030543421287673141474517193836674539021200273497247234239377197152886740089441244764040746031033853249619165575855536151377703553840682690455338251301099145570538909853922689089557241114721813255639003018728986437570469469152625675480712445830331372847003994175492743711237690495768305978820154412342213177631720073597712764400693199748282370945509513105988172503501528604046596404104353657704584975510671551596167849708653402931204885130800303595587452)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [291121621600943313329662244648699139585,68344497162750221343874805241348,38803229740869007490613434010052008860882437,29856974733472189069246165476152840,317876058045839865010221306329915910777189340681,2496254565131568479573111000453011660695117200725514,2528404746543126059400085774104453814802261200705037,565232676908339335781865885956937257,2463651767855367832768357773470247642535063770469935,64551307423889227499460477687344,118693197253530555953,1508733727825489673610526866956994853286201789192541746,1051739150345117590459956,8534839054684247048303482424,8533626586927744031986619961,1381168570329115016363695368819997626569400218252043200365696570,417433586983849442039111121861795524192335853748382915781681086317478529883707422119492,70580908382810644895949970019911,169727544829688739338316302635738251081983373182367233578574,96083462662540210547950556245478325559665101055193411462029822620243542,559878120758468183801602772959041116,1393962083591657975272665940582864705295966,2989207147565264664949718650439538203858530,359576782283967649014792691971842217572,298786750894781799593531869921193022049281185381,212686864563100137711684613937781184102,559878120776602071095822210579633767,297767842768886324823196557418796848744,317876188718921790901629088863432749535462856297,44217574414771062262949809348253291,8424816769656296485252339308,8478009210553350222332925551,308643157537002692560167869890296463687566857840,8369199393371902083465057905,169727598727312432884345987926624675698331783590873470703218,4333808419854371565697646094834919904885,528967173823801945143848164695053943,124710547331526497914,124710498953014875771,244587119903628209580067151134613476989,1041729107541934894618242,317876188748829664215520444113618378507552200323,4736716620163874957330856627724289185425,29856974723800044570458011318130322,1048517509358860717889171,69909257002875335211928843458197,1390571786530366542654478537733554285340792999029492461542151841,35988414008757817892911426515072458126628517,576495772315336434556851234006439590,8507248038050211569595913960,25962752021862809743211984640284426,11010154433193766429358441881198990657906973064599984314136,38803245693227757678421519348375142498998041,8507248038050141200851736347,38803245693227757678420338756772017273739036,38803245693227757678420338630653635521320733,2415141581289425205295754984909038144208604168820535,171419572584037446722650772720946214672264322782544740226878,25962752096817538724896699680036682,2382256366983988522483065166719515715091242722367310,1051739150345126180394838,6447142319150858909399628432974800611997187593574252355978955824945785835984741,29856974723800044138110248872810342,37484279947431151083997409745246065,567244099596145945448374876422084493,124710692467061364634,124710595710038120347,334986226591490000208190409502608758696,220641808556107092531775892415399176769850633125338018770546153728032859851906856582250153946224561,2382256366983995168867324337878390916436553053083570,169926008843429783985468743546615213530182874300335626177107619925077665427919429525746349114491955355444458861216459215201212346,36997581385001905579109333413795771,36962998660952077796381529571734864804583358,19721992341941900602135886924655322920127603866192680895,317875807621280274473383282847491917785927817155,2576346501550242626202427015868318481039117808035777849229788485368046821852380219007253417964704500745860956834510780498979572526643551508432,36997363477330665144080502691764179,69829975263817559083688843483940625445433302095500824400817708392041354717984873706134336440900096924983997276421351380967,1354808666516445528244528847147721310795187031901607878304307180,169926008843429783985468743546615213530182874300335626177107619925077665256279928948766796978357088314609830295917677530637768685,323754946131718659096720979134200796816762925565896981238490978750909773909911795625005456501355074656389847462379381859893772925735639039]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4830960700997139412337063364469577568177302631347392263500757223460051512296833318201926821708856929227525151222022420397078115781123718476661261653627047993704526540893040572654976336666048511093673559808779414058810046019018964537931436666300641189423725054599222075547309509969126061933380730413502823315204100168422318306615065497915692441059092873116839693439281202284441421977568347833118008836165304700320572843749858850313409387045083890608617583527509442328517231856285451295387560813468109091502867663690811714106495051966549864226633357417851329972261492246036335690712548892948901291978847677100170060093782848032660890142242470064411591811825601346853014186161320033938922508900217397219968745612961393527500846740375679979901305007236376227816057601988930644138866745976001671955204791147460749271906576419325677257952447506250014510268407522388365424989988131107088102926203052277140027768061587749281455262758002100577263996922408086594305061883673560699285125321648630444218845303124608345333008816931285510438425247806813323510539344164852392743934394046958501486131765334832107879482976257931988391746069225092773898825225013554584547388913626490225287922712800897529940546231671618194425887174584939575028782462218154436075306032601939477453927369338926403121986563133137720468298290900551759111770247165545488272819838005926335107847994510224557068921105203796618969413819377241231212317675843698936493356794784749587027700026131908767222846105832706023105925508572979400546106800996944337413882439881715111052468489283387048541152916531549053384847735520717358522873198998568719164666457139767472288890363309586996433414692915023435593905306693846625598042503012247068973912818627422372401599481018557950718078265635762608847541439569073355419652528137730425205896338667838045814460496178257204967002944102012797957711077393894777832678518040833267031102750531613218704934412900178090613834966199406295257267378891027113674642410539041833900590245042301292622263081997814682419051808596022066523397720749390734920726614577759226010772177155502864189990141981792302041341214542315285821750414113646169270113795347052782305264486939339768219729633394549803861944986985014645800474613284531701975948440105357590708314566246380351986404735546257881253312714740448060049993716610321230045726935513609961966604352962118156530331090513936342507416406128616992965498041362805752081638185831188117301313664951440273366777212847243626264405413851498946684710331860367692513105248014514890167894469064483869804753116452715534158923898166836953578359165655404148658597405677465406374658745962437018855420463728156516816088846089946322857025775237919040052383442817532916692162582223465820320167307321189741033166331836716769352871422216143336145715036336781199931849265565120449502589664780586384326453226952267536118755923701311369131286503586127071524727169329036946891812558947171512303741880301285107581909521082745795589861015361679088696922857616151079400641327605879285484890608627544283760488892433879880079787322974635298324)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [68560266232999867395110442211446,11692714150597724252638651903624679652037211101601711751135335717044,40242836263157024156127160406874310,6261846796260343450225059315813221121316085315176536096191863008794383029999831,27585225986601521151303505958017240,307071221517524085315119916800511416558,4677450348870318467740678905837886707953,2529427459355003072871142133728968144494813825046773,69909260629505039838295317289208,6448052028469488884194882853368263691565237157038714635097762446586178897352961,169747533139772849998264997498480421592794809516643319912734,2532094848803129553578328245082724296006305132811302336709314881638780905925703637373933831053025307986707659200670046509,317876188718921790901629089601302459705138780463,4692071856823952525224060317288225380664,37484250236870208234870812166822201,1508699382626204477849620033423121819631508835466484026,2529505155020585054826094090443733931412587174959426,36348613544294089912407404619766083,6262785655010401446158420822477384387749217715785325763351961292373838228724045,265864991200709287721135983646033287502,3442984308876380223987423580378045380753281784708700693654829499646343403987853247294576992,2382256366983995168867324337878390916436553053084001,578212478032840907416926284342532450,38803245693227757678422257308210083428473190,118693197253530556775,20721706229928632769135362788909023146701995238279780727,420334584775457877371949625590515182725458139773833055667933886109573397618820318763414,11391878473582455591516198332590457239382579762683886811075415382438,44946260495009246252532524147499155938201548462506,2967432401262328474184832146917868686907820,6262751421957509975770584755985755300570042895073113279989448453828850013542837,69832011851404886673827593201322810379589022684132485987234798638105616394841890903080735802689969747837956452830530345419,49977945474373227385092487093227455108194189284115781665336212930564647602364717516,1413671545703030680891715770642431212142116751502924313837607380,15505821482665338842386125273996557475916647446338499483210698106222695064939004482598117035150464723818974,231081287946930868176363025609412420303227906063126441967286820263385017580953309190462150751132129,28021669810723590411238942189911965956055542908641082486409231006132460770844417452767159884266,21455435434858912122328040051123608352295976116156527498866166764664132233748597270803809642699483152064320263433979539608598953415193425952741872,2601953167853034316637696399311994515962132797977762417260799836684527015952995845643276729247867022179927848171554226578172756397944681372159]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3979109421882234164412674341665461706682351051660735932012079259200738984324453776369905827678488592464795630116262025011199735357398074965873718532099801465552110791289963380757074744169014613849701370340741610127644554863149979898382713530378305168645518817488824023556233815539401605354838746531893579768430388021620971849789843156724039865611558161293754204553126056129237015527534624224988543624345832682788198234357407753410136300040878105828500572953939883891500502524007088238858578477572240697713796531562509453014635566589670309147633637794543321889505971694646879748761301933704154552909268190533825407334982477560465846775942737344417664825200466667866704579178828809920234298115916409219953649739977592689854120043443362669689063636052059606959741963118189540878385405107782377339010800537269101863233318021138390688567298441007829189906473592459338001630761824508549197502760880505424310034861881131911191980530807044305358495935613414171893147384067068442793689421822357669987016166402246237720046068488865563033456318413654515511568952796784072617201824564813455303732326599779818192504583922830805349469951973079315190595578728533691798036793494735071403786240042408152744194693823744310183798484314043187556622468309920826747455826149690456921399448926523050740223031194849144177853475896041570393980233886599481185389308265356991858834618559908427065266682561352467697171494100833733113079949259719163544578035157666714609531688769042100160452849211207724646145215736859701441786229505611374990746798761525854979180931401697677175110467722456878357042779751502829622354262327210255436777908586655267652972123781392236850893646415128835386442352876555337692662892216446195805070190971528736379534438668575761613628131002305981536166405361774133870425088120443817777478356569059921921719651298314042003861475394418247813832099208373431758463090323804644606854995042746746254369511439663288697249971787805198240054525245102555924418935986342278015193554414400817091010124576073194525896979409693369754254403491705083237911111274819830588909297913941913946252259481312900587325906774072936409445512031280829762250249034752312356255015871462867986630850555531842625280545549889177277286307722357979991662827295391352406451733024005712110218936171345867813441975954825077687627164441710881494492671376340308822405627642605775256484093178707455504802842449268217984326058452294120590413505517931112405349762656459508747479836435447903321869195347272768206924729703034455757633440945798464333983071405500123988217742292608051244807936142744538430950627768302689715113059337920283001890809683414319998397359498441279842829159552253742477203383886334832280548430735831184547271148109558017812655172226909038256390944781055334627642673310646277357722174494939021471333477669000314608328632451577208425580245512983372348889655361471983648445163808949911053042203648018692322011290922719502431752486009655940341)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [307072357332478814770138262654224013893,4686347399584424572515464324639320009419551270928036255653044323768991522699644239521837572641071480760811705073203375771410864966,572063841086710184447591927396919499514364935703385218015377155000597569508067065297356765340102314818651214792882259455220634,570911811031785120832488057880517534,4686346986182329830994471223434751535133103186751318097584878728060658820545846253158672092201421288762439974437000652194920373166,169752217435575359889763520031282538038665948287669267504066,297762730898504172587145648315885951939,570911811031784087796805531636145094,93332585773983479006945957263737324883899412647011031287986610233252816,96626879069418085563957942386668649808857989718394735163143498871199491381507113161786498516138666036228620542522125109013008473188442800251737742121461321145343]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 581991231312210690803786778593318540285769762107456605709360658920879388160581369626284351228252515983401279530766609932671733650822489831604578067701516193050325290888043736841641726398636487015239522220780807090625621819195611592729792265596775247761691697042023280250674949346170673294755957458898820096723346849845635708808402281156058981827629276627527478253235497759691347957980508015572735035876115090844361564366380368312558896529042384229281627381881295024640309013764471204550554770042438638482932669641499581539222577128425613260570340816163946246676737901585622768378461341754931080520802424308191118272615210573887183893283301683302648989713042742899360157452591425417565753206384909387374043063183443173910685054429129631081854872151728232709870997407418583579607252104826355327013447120113042116136336993378503313120914022692759109263203469678995434042193559309542123259857631324809854311598772403724379390519591719213040886302869201720959947395065705064971143401374362071487005073545568565655168103286563354987054484072458173634730563642986444569573630355403647120102431592676563373414234340843942763445906605519591447205911279822603696822849737271247838364689958899739177472719990372419292158553247208438731410285614640551815731687849410734695220576418111502773692301712345873559600463769935838261611381429123673643025824284727864593365122132859361459306936075323601540138842909661393550421181012464389219878683371121760043329930756317379871493913780072612325031769391575687317608335547535215711497895830945642999702866612721558748634869399569447207029978360382510746950110675396743145700354895004264896041950107698566583198420834068323390027956768991945875138360215532851839313067927680460116358423520896588779313609248730344394243290444436472678574536571954559441790654235114694381886199663185318389420619306970845470165117525234055451331594556280531580108629198406627480377843348822372149007042988226386555624205884721099241395704968057050165036813324114918176102714421345699633462822909709942689664119916195737425554201064783607227561799741834392870446451522705718856546152377902295282896155263336072886585560075563014657557999818617397114987653737524389081110731651997532908002820758565557734475907973533981408535699690894456022971871427993258591365861323970934537891360110861173085152670872003752001716293347335841214364832542032141672386033578118880001189480808084250395246067006684970102093623437209602004669595204164540441301928223320017930139878507528436901570772268430780085057078445329902147994115799599782810266283620469165986323287507726683498205366746225583520302666058955501289645185364674732616418357352615034959422407684648426500705920050583027948266447178355981476676044766677850952718945862887997600268733700564637369272002198533835288)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20718694437217863688757853893666881633166787740394691602,570977825789833797331625842996747287,35340325066742077302880592124989790138769482068415160969949552767923035178,20718695898719501019661096615905372776176590552347810942,25962752021862366931282223063637119,2571157996416705850811686707949459252914671842663553,29856974740725743986883362989513868,20718696629470319685112717977024618347681491958324370574,28558900518836120690591159595048079,317868653718875396469029431593271702896078855316,11391492407305896442882764830329341367921099149420748959149375724699,51297239830987010927253447469130848548808929558302873614524906371348171234675367073,4736712725743140097447671196215941438627,36347989610424589072672802137447588,90303078598085995632721248341554668179359770436418747811121336738847909,231022568347877050347139211543234000498582525728127905714740813683086525732195894387683769544973500,1393934830928694497194470562658971675925706,9501211930951250987515362522512777601813847344,2532094848803129553578328078204662046932581264399820638690398377959845627679439425019208918863825646244800184454612098365,20742921001395237302913664163498655639254787114565469676614880746785441343027640493872850518152888363807260394905129722158402,112491940957224730096798499366592459399173288020011601360493894,20718695898719501019661096615905372776176590552347811150,528804409455347000355631344335822159,550772566648874079226164017196014928,291119349386708020956235820473979608404,25962128087993308903481781278219605,291119349327285688964126331932235636054,12114131904622434874249428088745404909941162363805573258583,11169723907905111573182498394963010891301325192698925045074391833947,4333295112513194257991554461672841354595,11171039186890568821682341353345696099883626862095516997045939445099,1050918240397665323968698072262045245644141,5476927236468268019051990883694,8615833542823565050775149946,166460788153001488699692797606366575168747613729485026860411,20721134342616278674781539512696563857648812705957649790,64558970806875445844554490682758,123125231877737225607,1390571766925183996979182606924111423424422940920815050972831129,212686864563100137711684613937781185946,8369199392813455729671118242,8451637450077722649916710315,24015403003335005581428613681814959,173086936721102476723399191274286866193139825902307137592755,320709557613929532589255295683715988437328501336725578860125145095841378684961040669796282074330363139352820788706014195228896607965650378,11419293828651806340417814676939904665444064719,54639890717144559490152829339420123739043562880030158660672976,69907498015659915682935819312597,69235817621356081910089396624857,70580937397474190655024633322975,8533844848983805534307720672,70580937397621764607614309735910,36348603640773332817431042313723367,29856974723800044570495403303640552,29856974723800339592255804840254954,4542522855228540067276508693937036467691,64551321932034152465048713403884,2941500292524812669680147242478,13364714111732348604591701054101844184423554263557134720495,307072032952570814113705351774661451249,3169281252668745956693143199218,64551321932034152465048713403894,169727526882449881887257261509580735907185113176436405018106,37971137020589300861722612231446012,29856974723795912049418941108755966,896850608443695929128873394165444368976815542605338932625924595199]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 8270051371658145328225894121347894991844499746349565214140134841851105879565312787166387750032483232591157693495648693951000789125322676009337089857010379644706289353395001488099790026158836277381099220907880236793175522980599107807553633304636336208801982082699105181165542011026835359583500876696868854838290231803031077508344353563788189661540311086997688448586191327367928482583815065792379976235159701482409046734768437775358375009570737938684826454825618207004381134399092213998885261425742357704817347898584242710339365950471016689874803134609202911534227341868130814925498556923582484733088808014301204612603513569768125657362419633419002457991346081688207401893714808312690355195323788052576209874527745482607210534508506464351370684297025409605716670534763712534788164225903504277213974188406231811926931261251992921038371131587462305824901281739781275820340484638182499594798623467751628690244379733730397544169510986336421639509653453620228653560566743780678039685274289322382754600794940887847101297696886284750589541763724437232683248318576253891935119513364453413313861849797484149683559516909254394294328443846569451458512165988147813755854486860939938179835534430115798637860161823216200284863617305791761492428561771101203454741906193842177263133460766563423377075557977692145816619974217611829013356273776683447282658270585378690890446026278927191960965406086469594885385689838915472021273568910139766407933410517650761674133798748908273749028307375153800313375789427451781668060052109326145156526867505112385366931888159874008681416557924511432369960837457046496348662993979640786474375113422422371156350044410120969355180370866550817046899900002289147698520723908731706480212149548934046491439012533950384670843448140879502680307345697442545150015331092996718122211524775437475052945432857526518223196901736733350635543145833252403804103866250312503164541798285682502130783897698784643737237406501108506964340613001633632469437834404480189593792945286639328911574801739882244632281630601672588878404153279872641378106348380104385545975842426527971205750992928231820963566723758060568105405650458777086524885715911260251375576023816479491105106483239402585566899172255383192698385801905398808014547760049766009913590888574541010934442495802358386033828267438980775675670154825086618847019692631784914027614793766060235558156955948770152144428034474975578685460141720187059533848864506046710350534956131055022560720346566226741857888808452594973345875056303319518652322552333016119448170493162191361565447926187132593174503284950587736087733088171328698714277136132593614570613946977801128799737710113314921640741394911419208179944291546027890395109818890556438691963828287422365436794598362500490626518055727721193642494839646480484642809053390545693622546718882559754601073585035057618426135700282665308986804290682016753171466551279341016711557535476240335267832861665396565501913220948291084572895271692597704749054966640417146133563726065063054912771206958899472425922725385133507535657624626426047649792973824545910212070205922256247672852590893467963394313181661)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3169205088866370713557492833792,35537267702999088503080713903087110,36961719940942537676195388372331602817162762,40891873363220765287727499201748497,8507037007568299095548763666,169727526873315229044996735903330007274089072523248754859556,36707042511511401612078110431869873284062759,25962752021862662169265993644678696,578199712603116866558250497722916416,51302720960736669664359348801547781874901515867726497597443592785795155231609298502,25962752021862662169265993644678734,420225425039070986281223688367856529434478522324272455258511055455587055328411615600207,1363491687976696728494908428431833745780308841991135694384373328,35977482434718656412871274290937827579502162,25962752079892577304348280902131283,4736724327786591513478630894235364531890,4685670064870288616278837736862347497067542924635735442387188627516153847444085068346155091117566586641802341389230881342952152968,40242836255903469238386615511424961,1508699382626204477848403088846902719406072000389324741,271180037251692689122488069898568998854,21104814932513184870526021467828085754263257825672567098628028694981516555013019673596911988831788150336062298057862897851827355004589037104242687]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16358644252200760782443217224418421782175939860808823502868403080672415619918431650079970875740787327737336364616645761238329901459100698878024465355799680728048132819259747678012285148473626485257146821421352629471709742531073010363867180499940099933017549609264434177046561713948318439394350022210285313501479125652807789840322990769847339201502394362093172741723113024247258561361327671357934380375377979418366611154367194959022864852373421808360072226116882681819303197212692469493926955620005930799889680086732780487066140065564059836883650349630948381278034842984973816879740501908658763702213568622166552322783204954403096320824795785116530962449154307637367446697774868580403982248195758594308388378588028685145569703534703853631856917393889535847021226405966122725831510566985450956596828975860699660271932024919449159585669159007018215431767129373956383204125447010284374839040467645849553908913793030445540656318210649407878505867817478292160955385779524287274412222760921121045460388539144056899868010957360284909891590370545305067524871985315263775885609309786746749877649839131368113865498339264669338194891425647299605587659224591688690384430137544898845121228019856324529229569263874410000252199219945942876893805881500500678376607168563497091432832078967299494315669582043933361362392358794109151262557219797099578023343802992731685356890622986046367870215355731086069358676744361692003749442479690718292041472457977330646290610735493001889989885451607795869195951205346012070723300690730007903676998518514126707555253922809864628446658874282425257753065808345073982845905416146471060784185365126302927127041535150700023745586595692008107515599912282831072295527957990423067633353922049499489575057882796884900720181247164607056345979461954779388600725823614085131067397731195566588697290420378001333642275189858047429835690973722691701854799014595153847957348407032090492161752796081808917907544964175283967516057512973225546545403845934983331208268734151058014727564440404181253097509118219729341217219275651436069108161488056741377747676153016617276799438073576326532108388714638631308140664227552163548695911521078693083924839993260682301809844386408942287477473697430743181963864722249519255512887833495298924841870383476799878575919485145296224914487971820238049404056992482680242125654303053811486641081133382610753029263274539691308594100102869184950906968834406197008890977006316607040739653280496293660058243916489490872228948633924752847760539742705825035218061126360837536820309703883288225092654534686671146148100131491290408143661969008638429949955682321243570154915263625992366294925566957879099442031048941190995536272922020462747218284267461498247526701106590917829487252308616678218686225944336120546437083554794864234181977934391174122082423362117560182183732739090847262108429948282185166246251792038126363950510310852829613661731791048072787286)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [69821924937818774823529090536561618015220644208214359043006413646998452358757978601022290104127486131920968054469180891144,8615837084598515163938791433,554506273035526762797588609878532107,2480458991908939636263207534271931371537154284036111,70507835061685609888537574833840705932526149785595586712662794998425643098992922655984834150529398924296412967728700301329,70971833086654351275741372810059997128694768795244587812624554101554040718574073808144848549946923690882551818942553366548,7879798269517727965168902172,8451637450077652281172533277,559878120757253355600389289494290465,69829645272015664300083143893955660597838157083358263610760556023217008752487392601749621649088338643820890526840480964653,8113157069529850858218000178185144774432338882786959936975155628137932456411919156525844227903441456776630005592596531,65777072589721978407744739626400710600528237549782796518876668805373547404243778388879996517444598087933470999294702100533,8634002338938440380305313739508918169418236686268425060117097131575305591078897909295476559960201435403542619339464770,570896480361783624690214555511234629,744729421650964429752416716415099130692991454662617766207365107195863736399,37212167762996407835445112244949167908134994,4331966614783264034478430706935990952019,36348613619248818948144110744543316,8151539913789796376506343511,71879655309419555348142517357110953506658987567992484898808500487823124792213266368375838075001173822381601542433421762668,546263251111705454308454411314834941095289629335960633752151249774756935582596946259879632078227876202333364313681313463902321,334986226591504511008185324701949403340,1484768754816504719983741172768680247706303097623519438,307408744990638924299942382990173747627521561680988355406867075213257556178705210320323178301295548306685626026739779250242558418239987992,3367343201196612512266693288237,1631358829650352800327723979126577397204865651989127540,169926008994759348803629962008861413831269268591865321523439312087012313941446687206102832791607735384053258483826780376022491607,2521466896135075062695689343867439253848588708323801,1398365037029657369082907517479938440755332918339378632324646734566840155833194478966000718506291771766152741768435320618679815931166092832452446823490022,801690894012766176121692077010913193624995733144880012642886787527266505971429318990751925762216485789161863959443883827530482118895072936259213929739996724050633215]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 76793726153752865325080345488397495940839238802957532166949121798229588738202550803129707470714042839787369813746889436772092441377895726872451092982941695993350543806990808935909641066301235357857461228122440774784065173119261548087879206760256492596740886119537247709648914405761693349528733235014873565538100447307618527397674712887036026316699183209550740505180442886585237138474356893836744048772004073465572101279374858629983425956577003044319116806771169102228384475590697241168219031573617123540810366853394975318089511308434054981825665424571964212165143207968259779607535390701124599376141202533765414183839249685688315644848402280745145417482045399992357810972111030617016569872110744396320858843786421658531739783160415208747375523637237664677558753023330934274213367550045692902902044874646252103503776632455410116189569123133672765027146912525608492880463761325206108901862912286128986343677411508609585708030500295036311313960597545459466644888028588702733758017837982555756242147048142959413313557205136639594134544371004021417833198695293516627829909032349426382582697311702416782198114664908697782164731965893936439695236740500546069983223255061328679953223316623353734134792960752981747264118895645742163390227359161230173000924577094518599460005708797296527044682197563561316503531984619855880705495700909330447746799067507255632079749471343081480477259392331915364545375073072470340550600479115532149265833299484058788830258448620739783821996359001409128300517549916881656588296057373876868864766656288810647448223191692571792499658877173926438222994878301083828261305850223919533582092370320035199243806100906075702011877593110014404388418639313714893740214329806184314514294099025994590905274957315031330359639873057639088602034185284395035667745055114193608890102559026509947146084299744377790187145009271587815907062138088084150040641072655061555026426616239646130823092633396127340197722339756588381685347249391357529212700270097030946364014050186055964407388315885780148764043776186575639212207389359676339116184446558537586854950944527409593132985142862560167020568052446227754726896792751008907495608036064188371378374928433660434891715467404448232194379579102908286348088408077113132620512409431445913153667428516704637992037167949157340541551897494030000481031563936765868833596209319082458803100431172059302288121714368314529526516466537665574526294226768145442678958190568491525492201621102324888317334501546115170688382672059790622772038458875206581644802498826395348507233785174376836444707402201704086106683687691247548346703147951346840892772209381567448499011150238385497168957829143412221528225038995878082409379790746329110538949104949957517265738001206053266719869956789487261492988781480530188730260397892624592858331515259831091377540226655662308685194882727846036438387549825590790403678454744700197027076102452405833703675996440207946175208)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2931567749430542671314674819871,297767842154857184857697456816582468384,2532094851057895594060428728539268632370293028035158080078288195247124453001738608137042052672039387667055950771624452981,169926008994744569593866268470047996938139855644444491388222926906608776463390736452283976394167516867148439330948770937396372346,2484481971941244858753656802786230707649771896770995693393812245981282943262940476547955465145551872644999493835800498570913703371677,169927165923403734366956585280896175893599590601680958073359121929125987148589150414809332400272353913172639145005918490888086456,2609848224728101066345586381248222137737986963578008702360450328703950866914934148819160742640915540002095084596790805743588574675482825565183]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 50059544797286341591404554552909387378074270383265292187041419386695273043652477504702958504136314201353273053564305841943172781404996883824388946728928891173087657256438178065958615192591471870848533094145021735998628486915690107355279130175009594714204367207613446261874590739831067381996611754727698075246500734191264865403410734266613338474605056533979340563744697446815226662274271822978491713658867907828778556586342167074319454397010251591797024824128890949077959944833856195560235460892042642496844027593701379082700590098578193214543162768913109167920042738105958425148950505303914871686488732317987854314386680031822877898379850211276248540304016221327616742670518338127618198846412200808630749037569824113684334297598815571828095602104798357865666318483393899159122152634862298795984003323683429688357525301688549904312317415884799844015761401734377454766995224329412063576633928537579563111732070112672747562374376130304946025481317048559902053359143168061906968769951597931965340506046543910379972285548908905939260403813783671334186152767185423623146031014518387358235990791822603780531021140211118072661074392582963245508073873049628984647093607986859835251232909629566533507309854413786419306085241215752786558741622233914227747120234900399422819635207993644226971914530395643333536915551393167749940753358305820789404432501635605471708855769022588016870379522166705100857748521370533122452410269046567777379920826340054853119145870861638096973556527153728877948050622769487541687847385442799430868581106101319780005937548396852553839637980044003544793730769053607972365912274495955789353527271361283710665408974319985547549919119825344536770151827928139268008717360431940546665703942806295321424564784619363632461105036237008854350462771414614565106002969644074053154320267859065636761593657019099655610309447576855333101879929638139837152957641341254554804212189831906043030778732033494312659159119970344762977955453414516153365396078022814873010713434221636746092591782474696771182590195489828691429983816717298795855827246187539271086403230830067667231767761934913135717197522556666567179891041389434402344155746083411168334538021934710087577690674313807539835969406623373947417323459943191894181154295425973694963828407334208300348320429805544839790181204430604018262735621247937353783947535844118888072952391635585373973966667888829153317214924846481178216230373362834721212734775281461417200765983678202413635534750526077734150720641351219295140746311749765473830966585828557416868647216510402367169409797282883836714825046296730611376963891549184250062092683173704415738498539997060753103565690287947686813137577793554190839460792503646388191671246150804914389552295096259843248820642458521279120636066973334957364184260594315194844638541735610399903436802360328)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [572763808951891156921604470799705158,11676239053018351363564412300262118874911733577947261710686158951017315784659028605151669300889928029582119824833823717302223871234122827,323754941557887284796288701474658980239348703185296866129561461144979096898067093939580281228878627963758579356703390798212065216849617998,69610099752506958105523623159161050157961977810464781079841169118891876893414398697739118879921385770816869115664898565199,583219160578518777179254514404542856749016861463487190059763726710879206195014962444941518954567610314718044895276901274330193,575849358916059036645192398305494147067254467910951743388889063525004522526034204152693637612394036114229383757270044916163666,3022379892600531615642642686716841339279233160205180533250633965664760357508353508645245467293301500909212507112139848682479064032339,3072287947094706283115054142031416845941089027561945231603702598115823541048854769859965006603176013314965548909445112975400598873172,24759352733128636790013121725438616597882465481000883845164774328203931497598318977623783424334326093353726462016042565701560269734519893,24895634993934063081991119939417617448073773236129755981467553740550301364119581088247444246343156761896369434817217474064098007539885142,25077344675007964804628450891389618581662183576301585496537926290345461186147930569078992009021597653286560065218784018547481657947038807,25213626935813391096606449105368619431853491331430457632840705702691831052669192679702652831030428321829203038019958926910019395752404056,3061197268318223023676740485294844511127343279260441965303020679793365055817632267367805108978759455002575984065599498688084702241882,1670716666440943621928971361889545017034637712953508527499965581745670250801208855852848128355322208474424649172432572324926032214047864370865243,71879655309419280076792281660339648869161642044780201688036662697187432709714032506786514690738788065286445072896443393116,581401256661882968144862092356685296383229772722517933002299892160460671291555081618116653331971364496034321262176569179350109,4671454717327538345688273648263394468237898453160679712361067123041964963979220628804479532072182793619318101767474617378878366814,65777072589721703136394503996383075903311955782715352529425992145801993951106383909023366075791980336186063014156589704287,4763388597459166841285968058450904215067306426236872085936385395562083949125251789087544990398719601323730746522176784660282057824,1236035168962828963709727709631293438403682,29856974723799454148540265976341605,4594201648685261926,2532094848803129553578328078204662046932581264399820638690398377959866581594056867341150229750238330426725840849725400167,2529505155020585054420426079239484694295360849618207,570911811031785120832593610996786473,169926008883788522249260391164263156442255882225543267585843460470993983569291296737374823471417025339534676197765145543529571723,6261845691980951001401257622659800048697506801111205787898701206564908512159116,38385009171417404345787551434036075618782809689321744846203181228068493754715730543246883920151970918440053811188807075270749858145721,172870713001008720817989332978844738953094240416611843200201081458435220492085755510688327246550079784372536123645217862118941730043603483437515777532,21102381958721603648461732805442191850303700753100237530255823829691388486033874943263083145708020316464983167075159894719937374017628301842032127]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 104957648503263915355098433949454039125610538445058970156671157542868954102498307311941193632395536375864194963106761499209201824268314537984175492318364837847556660176587677702561809365208444102810354730589427628764410627623781159564943865238166226543775333642655359944492648920457712646544738112222145644169794097342792036379935537196687695043277705381584733064588388812346427777982198787070845389466255703456110162019845554564516067551249346591018964872578718805325300310840595808228663016778769883072921761506032865024351111290370409098049566907103606398881331621495824492246087414878481768342952965712190864572422594636222541218403505045233083092642607745811905994895110038552990143045677839993217166705950335796841575466033391224017769115767841273488337121782508729221314820815545026937640347474152239125757004907716757993153363582360784261732755094528774268562094770650726265756243827820513039766242865821123424430506358234480037266212172867489759183549490919118614870878912135713292068734150208221377235529381343069827074044355591829886427840125956577058535407639347891493314835251753031865592215728285036600725361529571067205756060641640681410838518161981909943612271309563107293829046170817781601770844474244127491374602564933336804853222737538044577989453117922059790052115784106207932206333493151030156249863458665050077786908943442317709339761323349071083573273338004685542785894809986261315298528178711077689411497409308891315484457899717443996799650245294320071432118255590294640606460535549402495491055256185092374715503270985851086580119427152934759851746620092973584917439196820610036824282925822613784342139509012608715262357026549672646439555575474124854262292985446927517519506366856287468727528191732337473843092552185831077853206027868230690131497978119694039053808727594796837620712755036860632512890432884228200051785647187370387172665778334588854978362585330263037841351492085529219554687796383354546582460728963881559037149191874316191016903144001059899472183399996105246153346572422735578832846456946593139814976834841462379474220473491548022079807116774396933416609714030261566819448630694233661739452785015295625572826580381480109140862233429443705494530357922571009035197576626578030157949923097468470714326200669604535793501492879913685326902124288451131768159149871361650970390642949648118886554748928013981590827121003304304802405548577596653896731672369850166328319536530214858043929591592103146306198458195206780370118714752391751950000441349736725421053330706846022078891870632535803628717367579257375698185556500443682799488314833181081972027223840969664236660017395634724577441061238686243402159653311638363737174606515641184712447759868127090916619850343581955056231970608553035495216568702795161152167444649583383941894933187178999254751776114901537424240218557902204624391898911057219816071584274470055875096706693374486606099101628104157417514593845513)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309093609473038275583292001733967535025949861376931230308886520747051468222587820436915131420244491994936821420238714,8523184196511080907520778939227264255591449919570240991363492556375864498596562004450873936118337610163773978116728699,8577361955031123316437662619364961724573434561067130980531921459806702366032370669041568552218804369169883091603400572,4671454800191533456953719210854706960443924029795574588627554380041369682728730477390798895078743418819619155076218650582577162122,4474988553107091079439835636361940425105234493983203702454859490215451322519353481221733466858619427876516827400146613465340028813,1038482426398829167847310,528804518394070457667245122433165199,66654634071727800977410382777493474469978691735747158957614536536501354666401169783760784613820777177338108232756703111058,362235157135993127840170233060392806292,4437010450491282843585693624213,3169281252668782003083959248790,291121621600943313329644225852143150999,291119349317379750798204060474693232536,29856974740725743986883362721015705,128285918017289500638190696432440453018,40891873363220322565869724802787227,68258453331945841872707645030143289945532984189983180172370706884075435374565045577214828920872526061627618602912556623773,126764632968600561566,26773998929514030035176186486007712,35498359543234642780841509158991834717988769,3169281252668782003083959248802,300704092246325790642519141600410072214281496483,306363914324462749652548171708266517465489042492387833919321181961197889760480322019910804169999254553077194369819180133715242685770606507,290713358405360494887909672102728216237387655086,2627259828078297620558809510227600026474779358182977734572089588971694430105468886461023254995084585810367452403836535466847069442467738789808,4912451969686253803995791796147,8533844848983805534306936757,583287600298283480776603021884488682228617124150089094391826493053951102363847291488118711562941957601975882899807808723724222,71879655310622155934434143334367110664752427459573045344008867031617176975323478152298587261082304190742002166429711968195,40891873363220322565889516012087236,71879655309419280076792281660339648869161642044780201741963138451599627759887376773448929839930088166008271755984892962763,66662350711986609571100879383385706957266833095615612539668575286057614005570944746098202450368208189489449216846283777996,40242836246231619959664590447880142,4823762012748654050936061688621853991537391495775215494317371659557909815501564378024385294714579133207564972294817095113966200789,169927083291389162438055474437657692728404780048522187773141827954042105474299245516502034900324560494474227232484577745918076889,528804558033539601606722525914572763,4823762260674915400262791221853067622965864742506836657812312233368625765040108943004277610722135088883895982841322514271432714205,4762839094513625028295218681354411289304605280636862549416676235527353306972391009552630730446010425884152078926148156228710279134,68470278517257658579512201078807281939173646271019063375670601059238030172922559370424854491734606951356512026985171625954,37402181705077668505138900214862399730836619395557008574931733185936847651885043389742625987609812569726716189381226075762218223380451,4565696008920613831193621647268965069352658931468998230357648138570606448741925922509998819194281833896420096759789778425757149157,313496019316770187182769683356824071942542902525836882772155886551996656988664163566795443589578825992380057160524738097008482231271925736,126767874299082418158,528966856911151888086497790519257072,4474470615513429669942753972553602954182845652797402419929084975101352211428199634216502942409448524851442687285952907920151783411,1655301149071541764606493035640075980241341581257779190,581550966646875081539933227021664730260262687463945197443093220661278649873286406380659889013976686629960975041526401280878584,71193745187807467917389467090398297942995222346617088630324150442112933805971684353226432296789004730543216765332757784569,588905214299667499043625069975488817638902856667341338269733719303536765900523438471230762989760809234305807026486750405044219,69691375927707477293315879184382,308777484754361237425357806133830616299435304959]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 62001508569720554164041445779214796182418698011275191488478421466028620407231971228773842870357370908120506173511530606398213951252128645519117517381605037663932745143469720379842630704640210784789364465310019051393642659419222918223397270082638137877961058382395599833137829573049740229259989482966739737466166148609677651489786887190160453991839462959206247223731150220652376259440327248806412756423577972685994637046045293450852998139367432608209157962227947275471199845781969372593974874873669015461082915256623579208024761718965678002020389437294043117498220275961056039884353576601982003855951164196398499166894170255424500065364732323324133443142413011551691869754293914358430992234730646196823861335753893742502086564082053293973366518294029447408987705097183940667147805349986298596444136257363553340548396222387017243734616736933711474822551980626789431425681140641897044438185036480790999315435784750259064538600565927369784944741872186320344830548924274453032756020837945271097671033507855796118449252748788945575886795817906033240846803558649475839092485092450266964533569030960620217744681919987677510555470357978824722581726931026818093929865456538877640917884364634982265464570858199678865766094768621418566363129573393784649362730035367681675343320316656486740671984916540772517382806112376748014799919913149877942657014276801664419240408860743142238042131651803339924733820219912850156549757752481106247692661770058746270847204534919198630040781213908830986996655751828140761517299493399677117494836869790782289091546396839762353787618097446678814305763165895259333538272032528796107804868781425002369259150889774536786035036025775526904818016228545363720185705319200493806531944186803254283411413717408275994657667530356632506871906281035311644013068413266010710862627026595145097106734224609787136170892773018262113724378674772383348097151661865558113798215994343176466976813355516566048764763049239178742224019337042001692442785276138948064221119299710361506616092145829831612196921288371895982392910609052751583496716011874005118335676529639145484970900427598351354168448744980747414947721524931343672716416832646677939743629055567243376972662282223479221274730609844543507902293014555507390658347942992188397965958700483607376204635889078039132883865590912957879575795585677330291496142777561058601645885459616707909948311513732941470733629992838261642899114441765613106576824499457572618125614365974419519814827156263493179668206859884926641988476731199257173864739708569549594087402301856973846592339499706107152934541130242512588644614998162196719311761532855939856303799616591429188419239708654792051223516670090740812736149210838135247296695872078427386976732041831257979611452983677523643223802979512458295819440034792354966965252385873538496655151589079843709502243488470993808599240472258603619770480934112646343907937180364640395855114041951842343944628617479516551931207857504798594468908755962886079684482419571789940687975055343872077820046905528078782470129)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [20743082436344684942875494983917233134642978180130897983272356710250367704020333413840722051370548530363792191479509269194754,44706442003993824951687834073830596899308729818911910705440681192672064640477187799296970327279152861855263839879011703564294,2651904930412670514137088291321650238099648903413536966066999018966556107418641978660952308475606066117438730380215743332446514526868247521289,46359081906264985874166873347681223986652560433659340166185278268484679841972363420990265995106509510017806445467475506210834,169926008843427321360118191748097764923022580129865392109300552189309163848081293920367309110949674483011507826880504477515884567,1393966071032206892333433952576040139663391,11010178381725551038460144660317675635588444486701069477920,66662350711986609571100879383385706957266833095615612539668575286057614005570944746098202450368208189489449216846283778081,4823762508560814322499067776915027567086383998806520371985931513141222558404365653659835130600863443936507293198230885021870303272,560908521613374739285209750410122715677788604589206927804545633448672526757896483491000548005723387500428177230174802921236527,68478272202872535571884658888201028816189474448115405782299516657563255467532742050834283345952909761780918056242678704176,20743052159593403728032547916464897289154117105389373234137896443371125087209010866005750822664306650253437470403563712784433,559173249695300336859744884149901268441331579595759253814903589667847350600665085760810271152259062098671960345123589867022386,374358228479793047758560936259979874135640793248697230607837018691749526985036889290178675423196779564664131701533239897781020723,575782280912390102730122882533802102507134477740416640411834510203631762196760161481491955053870552631138923117756828845451316,25122755452487657525002450315871453126387078212183769152102801418173159611089547104130115026047258410921850772703551598338977072393857077,68942299779345924254947866073700395120068447267568859731346276721911706271405221825902256306070125692053787512427524499510,68258453331945841859266988758976050186019593686867345277465542739795834966218539536749094678333770574165255344751221254199,366235172735298472974639800954873183598229356504432142985267254295417628622325095472678750405313558144456930888169752870938323000,379773598976122764281175026463384334493915084411540622356216861622637459226844751835178625435118927178135598910442231249009485881,45036969968684488676263042731615681906995751067730777727615980677935868259499740729339887574227078940322624021417428789602362,4595480546650427272068109249242222732177594862671874253828166820494719640907224920703069290906188603250963899920407610289522059324,37646176638160300212781800663066991096672272188249799369790590549809613165840261283777365569725889702891514591412082518294771118745661,37901382742012958516056544863624831303600935037470606228109775857647101468798200307682350670148721778689380950936049778968809391106110,560908521613374739175121816842666036790409482678462899485531835129726709961324238101860704338191879679551977173532741969487936,2967432401262328458466435182585465026750533,588838136294762742590928172174507292110538702444447809319322045049016171437630637852114792146801358285238905938232039809591375,36348613619257083251618719209007201,35340325066742077302880592124989817362689118543427250789795662162241169506,40242836246231619887554211526125674,71879655309419280076792281660339648869161642044780201688036662696574431500212323709753999398732126988891325168673154508930,40891863462119040783928672781084804,36348613544294089912403003083106437,196734181878692968323995854476166867078,11010205320123730321662732990636512262117062784849701611727,71879655309419280076792281660339648869161642044780201822842978453051547143888422034507821860841521433629989199295723710676,51428001000315908326980150339729829528811270241782253816883419,7562686336712226272553976057910646300913928514683131599530447865293118,71879655312576143363301972579971158521281155866349613224700589164045643063638276061193941486044101757398129727352281868734,4823782918663823628787210215117334455714780295010095462680744273033963739680030687041155925717029208488054540750447049651750283737,39516424254654316945803649339706012551798495400006618968404145225336567058258240945573459093270436576125654744783854857390535345285604,21726817782901662289056934310935192732321770311810467216958592286271507840204024036474198202635269359402800467325332592533938399097214106815539711]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 68029464529003974424438690739303822191335171095097900455633208052921337067237926553353036091450987716815866809223710015507701663495674471499374989965831741598727281509369583846178074196705139483380455722485952489481658714071146967485966414418573794132253136465951373802780700245113215529104715519861169361183403149268574987879560519263343119643174332694823603505353747987327308811734689165692392023905246761643916026665116019645685985924400646662359715879885914833239192357677485488387998824745608843122808884939966170937122308874805294438425160926815923817510378123580863498030901857163836532269390426075567213923348302659110183315864761688973420462864653620674686935547787361812950402384626175521933371716412450976095639006666129754932998283218672223658510471860039130801102622535436034655166563365475652506173703092882434674706515936793626555550760743487434943008627994661953098790104382215103896477319809866021147699969210204565909777398857537579268638286564539504258915343029494563922684071449003379730932704708291051230996905136120889316055614458085302297442818626643561289381262089662367235848612682640244707364693140549108569300682790405798038644721533104595225982827390042963726635766121189840491558485565121663806537359230302744225710769091371432717855526332210702197563963486073638938226094078374614799630888588117706204943638531244855336713676174077194654656307726325925469555666832307764849204055947764544728237911584653713734810650664781206970183479104153184068415241071417988363329190024939719241339089009719499348428972950141003046182530338305107665345556908403754077113889084933672883553367006158195607678649245575311263413491300727914870993948689425710078671300050162492900643818235003444970848884768682755627316019711780400774442956625685345988626055976491077816234063497752797977959034881812397768735274309766472819353329273739594128802362516308458437765796409662188809754558229057352961527589982250427253275235902279570158221556901203110894094260211609842470440472490662129917463799129071200975374658827682846047115525323656046327888719524518412343696296991451299564539443732876690987051761512736231365933970019915735151336757500805350332052153915425557890557430385952502964775123482708042553413737641339458440861641013687914512807322275265107199377614465998926086878457696997804268925875038613000865538070474208972292083130093206217835345669733702401942745046713467404104600253127127687188688589140967295867275220930280054950226335588991637970245151777351539426255358207696831142208944408200844759924898558310458219651017478249924751119038010710986173626859148409369225077341641605331956278924589193901819638647060447959223380523186656896905144472454376424397936587381857916231400526465719177853333088435545293408270772892893492601823232564369962517601793421455328229573208384972088590772202303040399143620914660538595383890155541452443248697809626860225446193385468195696278767224334209729682762127253907719085103612004098040876764944138460)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8774371986013095712499057819865679793598833257419458213871662926827930974889856722098639883493228947373916231554935406,37402242627995752214449779641743097924276637414604732212184562987288855973677479489272078932639524127446187210113979398549750467897972,570245937173771770713900591829027645048571588520590785200325576543208613695156053960205995416437937120540346717047258219653758,4671454965465642123064269934882317175389400303551866264889129002652759487738780320131106130481183930735768436020707746858229934727,69610099754912287734187073237278252575135975035610585080976105105334756378709729841939805047854346937004541970140390075019,570245937198398024586647141336702045111161347148765622244595645193860749474682426160538966581349284205642610759380371446540945,313497427839067836123662567569646448676999752902957841560777689996927504006391291821939723684449332175171450444183482833673897259026197155,45698025937474737275214958039648452946824155750695058946900629473210274050736052075165076784666794225170215233442452147907237,184169367571315322725134444112179844047429137705640,4762839094584244505213400324050093782644090801966948120866020134363192009210319287076401965452149251275290034136997610451462367914,290713358404030455565921243830177527823188732588,36348613544294089912403001204058797,36348613544294089948449396315564718,546034762315594145606945856806851905249571404885491839739588965983603812873764601081453650761720834696038779895634458423962288,297767842154857184562459473043316910770,588838166586293383821141506573860793819075285950541584205604502573527426145953667978522253434638161230509506204610454507072179,8690642722845757444172964859652874614263038811469719139702272803343908816125425149549384567701598501637202147075533493,171281834968326137672457569341292696669833547971748041151419599419111999145974410671402885378133200772029230661623691856064916162,2532120709826915751198745166554536305359670645791368962129461269962885182317862786679229815774559223966229939277852158668,108344657156504303396517693601869933263,4437086614293694133112160037584,2484484681609741625291354122584989219111545631995413504573147441684678730909119922451793296019027328364534776391201665730427580689150,20742921001393132861953189391294047728658870749847553406826545895900734889153335430811880096724923414851481914856415078493036,5568285393234369653362545031671211999187689261241911026710510086672950167178767925415862336398432679045066791320308263841,3022506478869283250313518204369175081343060681446726787044944232399658001356189981955484590883679776238270063771151499872467480062901,2459505587663752669124406952159337828790694371186282556921036104251661302483536201988440577486095434197090429686840727291955040740873940872137,169926008843427321360081473372247589191131572501847097526075640556520123386210524729030684107714289829388654615336620436773514204,20742921001393132861953189391294047728658870749847554511159884572961535985310195229717893801205019481188593626102990052109277,1392033864445356616581787429865453070906154585620681748291793883887117980843341971636648111461009579694002538425034564229853190663167]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 95663723175704826609651871377087545304632404040069576789473180074360997273093621643168977259757581728362731220007978073709773368677582929681261684339707522115922226976947144095617940615163894183254396743941383063272782890405692930252174746978509764289490042002219685072443335204933103662614611979112195057750383448156299228875912132599529952087734377867772377849173779201849378634415666372583728955879624810904423786956828922713816618010574523766313403756329634057702234259974314267737896562721909357413500626282272323810847857507058305259748115955875751227518367666567719211252934085991718818303087363492164007914472219645932781985366627804523224709128411198141561133559177058602809374239955565029982692966026522179029603510020672180941509055584569334996848992946643668206657434420548595152621449169517918920329915778807044819656194667161974717875211605468048850013312221977153434874268316735135490329353972532746832173225691150887505313187920137056046161950986196797752756232603403597772518177386240955416331586961249916773097185657474655593733452983326739987692365857507542931961013577854042565954191166431237955791884497176631651693399969093083105973762854224601149135812978993238266894356656647648691228069165214105413099024420456206794378537861451281153763831734303898321667817976076956350357541607882249556907007407283403220752071702815430567915478599161785582937144053138387858559824995178729997787986150577077335060365274463932238600800876696455819816231648358634479614683805337477507143497657821867301957794495761749607550039078152462869125372840262275193330929123156298000678001971330084700038107625151423035721074352346576334881897408575269761136096593589514069408011820553754365585342466415227803958536396405615183176759546952027978029978576853272105270115916437136133328225713933299665124818758050745036563825487259251967907186447257044610931357051872101537841627522065273212060204912042875045617379691985813206353209243047602767506522648383857540760443526946738519500213280184700557206735569027664524638096271988119569592368389122618137618094861110788033720241613841904280467080150642221137816325906537592542131988762060142134712949715643750274422791423494816526612444002704349507417090805190218502869069607588653654197267583081520193437626094099318578276686952691192994392301783300162867365461988115662724034460061361010389014587240200209062078237878633592500393315643395946943815029399986853838504112089250383540867898072130985805228702442081427834140164757829282454027963528940122003571009691094339675916774111253486072146939410859821206060262012739006942198711334929241359137161129205012181064876204228020631021204895359482450746288065932112924878773041935106568015173482014609458208341171295508874631478259978624020167102485208121315030634915019727806354885582907454414124521866952424813083439468561699666956329887474474528260745003526094629412620)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [69691372300930018442830211558540,169927744347357952686654410674479057087213526279562820686561859347326176318619052531523687606357338641844324044839247500137311373,8589247504806682855256206478,170604913767240972556177661525731038279913513124474011460487779651182390536859744981083909545479102392127544084139856585197464720,69691375925493147428529279970450,38313243082525767351176026633343068502338708,20742921001394034849111283414039912074406149577408030519088503812095653125484785517420122176155289044984855051090449636895893,171958839053606102250780100489039581589842522925297765404926654970913268913633038962609991462582827645805772247525558234279685270,1425322150026654219185108923371840682972623727776765345542744012548381173732825642350714948253032183734751695716148178095194488548503,38313243082525767351178093281168873294507160,20991069220407744290373170544558833039889204085457942966994393911031210321049537675066371359595262880986891808101213591940249,309093609473006916969317039717645164261145453897827169400849132178732204954099495689543388135480011400576754071481583,570911791224741243513593725497486577,20743001725025472232993300025891540995394751601800903775583531814807710437601613110390399173513071424500863168243236398542068,374358393985911812076268811382700611759517713938106972408026483752069923438125535864238824326060066612080947176532384137124883704,1686018005579074404149935169036528389066769003908496148889266063125230696678188435872639511423395309035943969750864513512838515197081536419704063,2532114553263447564561368014326863536317849658826197936085999318200252614679122965187549284755483771355672741110572231948,35487470508304498970449370584720874760416622,768732025413908278272348267466291185882813251850826717445237647740981913015540113502311518887846322543190056690300470154011820945421276728369949194964016135967714702,304228825582677046121696146413574358831774952327140196008818900777038105964109395834086694075958905613097906935574694046655285204491546111]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 28787041037314162954401978264981666501523755916434665232715954670886213096795426904390431616665442141216197563076005106873075975911581690758061188460767767735959821215968813261174879402029020433750373712892571970030561153737516741882758594006783336998017946588228976195067346133897926168952787370395761338150378104094800174461270367773675930139004892859121440640493065379429140005204089429934844566192618718870823190048687931949850714773228502554827563564754468317237196074649976141770926583928161372956344521036535818399642506443663003795361551026888999355883927645883450937700179819846930949758168377313888984605112936875494347043160932454440771173139121592659527908264948241675319299816754341402020032242565860646734056403905280111561170653421369555369193152982460417630048667482359152966598611838192884473925485606931874291564101718647066263455966516403535554019530559990541057568945458712436169791872676290472932934046897465835399058575702272879410985808506583542220725923334638327856290214811815198989368388922970571619935626171063786306264725976387186320685783713891717032821079366467754122767806977456911788364234902752471683277291367774438129246118244210173200607452600419320081596761623160396034776758315222626420013361748300525984539821945380055177317545917034272036167384809907507862739809019299689577067952515150630598774588375120708361100133361652888278905622210996478214582548776097124234798243318959210048414789742073256397284979127502974805710632654657257182548473353795665595050022739599201708602481311346430044116181442578140627974289461620381542235647315575034037611515451199423572346754632205737005340827557282923302521157714195148707134231257100103181529587879550550438969266933817020581236605663669134950833258372478926548206939196491095692139146742292140253882326329960987529449668597612309366716343710773802722600563998519833236203427390119765986884204039904636557165810920087001615916841794797793284366268026822714295204266506324278829315913837884037483517496964298523316346945466356598984020567653288853189490689024389222607778254479382023289343229053384451433469141982317585357987188480439782556092605782486531974987656098779922507852589627213828676926701522746335102336173061500236018868456876678842080396404960144175788736992132329513400886118384795797093174743165384891987251707849187899088358386303343776715325115661215219128958520511492054200134227398711862458149743868889734394981395803382213763826687994010713738096322691566228738136975579172502012579629932518113384706957213482377881528972048461029874709433963894178468496825703588790471528782174075106163812869277020526354344184068497107540929937419772076267179707763085998831573529161355260276611984749907174057900332006698225972688002325774708269946301760869598694266478445035665820691845623265901795868262587177607856194401997922180930415432540585338769741)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [37731153500122914669077564948794380138818627684059002927339369961807899571634069325466858544295611790260963487722]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 491 s15 11776 (Replay.Compact.unpack 491 11776 976780332918240767563392646364525745799463356921382620664219987737944610286259353054978009838316725927207211607226938769570752677899463912410096169327066379336055772849113267013637444947830271964865539440332092737115474591182877805025552158742949957038743301633317608426891577223500936736513649985779868462231886284156724020694855113276650407574793910065549954151742262072660540348998499929972292671125824407185397653354155069867758155353592558114853959806272510764970238042184155138480029635653428107838901712160011095012728010944616027470040856684655920264744820170941076811556997973726821908356028685687711422511707155165013764840761678173163020631643649426140652412403487449253478948669045904872758145031047224727622513671894924720497989810461562780965938208457045935193285751929538709613747948618649017831501400455190699351924670621272003846630883909896816588726538826959491906016581483501556714111956245328213437501466761842123302318521591730994477042496705947648980999246473853482249032179568133776380064759453471528560505846860828818885191739777839359995634937768228867247078754071761133370016158717155894258388032109387857152675851261796676365553509115390906128805330253785381558740250812635201848897042507469161941571931536624152117586722016760407754135978361169754401071387566246127373621091303493726812581228120000965361831813959388213297070662724294582949030378931558734566262556090001659403214370256762304486533121769854175676693679171499228695703848696240185019649459230040934088480113182715926717362388776289626124224085757957191423487053112006624227344391234930656539818120005897215228788540966945183155660077272248928983251031286164680182171160621038233901072088044719106610888615983257601850017123652066321233280904418349092059607732484609027833665996170771014321924263878831579565032468156972856771902682811565578751178789950034048320502246382569382310100114348797433527745078093911669004372647081764551332478149161191980933389738910084973499616036703881000822656787495344953421600249023290464118075309593759053928517899334160692406305866011061523142993071602654096056588245411622942921490907217122982108798476665473184760288595285408580894333745947389956594583280797521529709565022148224105718814744384668181512634121314036149415793783837417285850811071549924119341878769572940144879002003065555805339423319046253485940062542691624039913280453762078690240797671450699700168470980937557692963286502156221627729795872020710245776850216443295803152884412912610271657253626811439691610065728004508244531276542390502709502826179947608126762553020600083787732566037043307008344502282858428494619698582272921339690422682414724666699337938911223873160768017349866494461740943004550560647962442756329120539162155418311459097092379399877942116500388342990634486891172543128165309282152109994011870916423842901733382755402349446439595999028987646050594429162796767669857942346762198947305487599403460416739020486682871673292219918491030550929387412254672343670180326711093105063368867859601178428222647481276)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496746553605065331298934898848919638151646492374336072 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12266
  rw [show get s16 12266 = 3618503004345730155203496746553605065331298934898848919638151646492374336072 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496746553605065331298934898848919638151646492374336072)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b14 : f 14 = true)
    (b15 : f 15 = false)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b33 : f 33 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496746553605065331298934898848919638151646492374336072 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496746553605065331298934898848919638151646492374336072 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=29 ∨ z.val=30 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=66 ∨ z.val=97 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b14,b15,b20,b22,b23,b26,b29,b33,b48,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b14 b15 b20 b22 b23 b26 b29 b33 b48 b49 b51 b61 b64 b65 b67 b76 b77 b78 b86 b90 b102 b113 b125
