import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 101716973625397) (leaf 39729766433))) (.fork (.fork (leaf 138003676356763) (leaf 83022725570691)) (.fork (leaf 66526426882121) (leaf 16084282273381965851))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 123710025212121)) (.fork (leaf 442166977231) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 57842559) (leaf 72022508068867)) (.fork (leaf 130303738880045) (leaf 141304224768221))) (.fork (.fork (leaf 70927023824959) (leaf 4506053)) (.fork (leaf 118209782161559) (leaf 42548682827))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))) (.fork (.fork (leaf 97318524526761) (leaf 136903762043033)) (.fork (leaf 107211444477955) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 72018749857795) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 125908377247941)) (.fork (leaf 1198399711211152762293703704676) (leaf 4473269))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52232641437727) (.fork (leaf 41206341687) (leaf 114912724033677))) (.fork (.fork (leaf 4292977) (leaf 105014166282395)) (.fork (leaf 57236277) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))) (.fork (.fork (leaf 103915996946589) (leaf 689)) (.fork (leaf 123709890961569) (leaf 113811198713999))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 4588029))) (.fork (.fork (leaf 54225993848) (leaf 55794309)) (.fork (leaf 43433863667727) (leaf 43219853397)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 66528440279127) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 4440491) (leaf 139105066770555))) (.fork (.fork (leaf 130307766132963) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 123709890928797))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4489629) (leaf 467537224469))) (.fork (.fork (leaf 85218258280467) (leaf 67627146567755)) (.fork (leaf 673) (leaf 4506029)))) (.fork (.fork (.fork (leaf 4424189) (leaf 4538837)) (.fork (leaf 62129454227529) (leaf 455724622579))) (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 123710025097375) (leaf 1138971334737397541162416439372))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (.fork (leaf 132503030833321) (leaf 67626072629275)) (.fork (leaf 136903762026649) (leaf 107213323526147)))) (.fork (.fork (.fork (leaf 4243787) (leaf 102815008776219)) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 97318390046765)) (.fork (leaf 4374829) (leaf 4276583))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51809779796) (.fork (leaf 56630687899719) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42145980485)) (.fork (leaf 114912723574861) (leaf 57285435)))) (.fork (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (.fork (leaf 4588009) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167))))) :=
  ⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 62127843418129))) (.fork (.fork (leaf 100616656707719) (leaf 476933612333)) (.fork (leaf 140204578889951) (leaf 96214717030447)))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 123708011454609)) (.fork (leaf 4440523) (leaf 4538779))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 48453926946) (leaf 55530505183301))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 450892194535) (leaf 1049843277505555235159850156072)))) (.fork (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 4325685) (leaf 138003407790235)) (.fork (leaf 112706183635021) (leaf 4407791)))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 57056031)) (.fork (leaf 15940131898786537499) (leaf 136905372803241))) (.fork (.fork (leaf 136901614280873) (leaf 44964896879)) (.fork (leaf 44535523156041) (leaf 4440533))))) :=
  ⟨⟨⟨(monoC true 14 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 140202833862871))) (.fork (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)) (.fork (leaf 88521357598865) (leaf 57465681)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 4325683))) (.fork (.fork (leaf 123709622493337) (leaf 703197093815532109814848192524)) (.fork (leaf 16480603444543774819) (leaf 130307497500845))))) :=
  ⟨⟨⟨(monoC true 16 6 (by decide)),⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120407060602907) (.fork (leaf 56548065) (leaf 4374801))) (.fork (.fork (leaf 4489697) (leaf 54663675)) (.fork (leaf 4276601) (leaf 72022507954179)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)) (.fork (leaf 4243837) (leaf 51407077454))) (.fork (.fork (leaf 4473317) (leaf 4571573)) (.fork (leaf 623) (leaf 767577834835412069279418597398))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 121510062301325) (leaf 141304224751841))) (.fork (.fork (leaf 123709622509781) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 106115691372719)))) (.fork (.fork (.fork (leaf 42686259806) (leaf 444985893593)) (.fork (leaf 44535388905489) (leaf 58203051))) (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 4587981) (leaf 136905641205941))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 57662313) (leaf 4473267))) (.fork (.fork (leaf 140203907735727) (leaf 4440475)) (.fork (leaf 464852542219) (leaf 48051224604)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 4243795))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 140204578660475))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889607261) (.fork (leaf 61029808365639) (leaf 50601672770))) (.fork (.fork (leaf 134706081079523) (leaf 99516339658901)) (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 911196409186092210184164016208) (leaf 4571549))) (.fork (.fork (leaf 57105189) (leaf 141304358969569)) (.fork (leaf 4407767) (leaf 68727060930605))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 69823216672815)) (.fork (leaf 113809185431687) (leaf 443643552467)))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4489725))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 123709890896077) (leaf 69827109511271))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 88521223381137) (leaf 57613155))) (.fork (.fork (leaf 132503030833297) (leaf 136904298930329)) (.fork (leaf 4432411) (leaf 4374813)))) (.fork (.fork (.fork (leaf 16228415060087103611) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (.fork (leaf 123709085556881) (leaf 137997098901619)) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023825015) (.fork (leaf 52212482138) (leaf 56630687948871))) (.fork (.fork (leaf 118208171548823) (leaf 437334549187)) (.fork (leaf 713101823203226734181224742928) (leaf 121509793800269)))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4407711) (leaf 4506031))) (.fork (.fork (leaf 141303956250817) (leaf 123709622509721)) (.fork (leaf 76425118900227) (leaf 69826572574823))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 4260169) (leaf 138004481728715))) (.fork (.fork (leaf 4538777) (leaf 124801482776611)) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)))) (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 62127843385361) (leaf 100617059360903))) (.fork (.fork (leaf 58399683) (leaf 11545476112387)) (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 655) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 99517816021045)))) (.fork (.fork (.fork (leaf 583) (leaf 83022322917507)) (.fork (leaf 1223161534422098876556561989742) (leaf 88521223397517))) (.fork (.fork (leaf 56908557) (leaf 4424129)) (.fork (leaf 48856629288) (leaf 46734143692805))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347)))) (.fork (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 4506001) (leaf 101716973494325))) (.fork (.fork (leaf 593) (leaf 4276533)) (.fork (leaf 138003407855771) (leaf 91818818592899))))) :=
  ⟨⟨⟨(monoC true 13 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 16079778123998781467))) (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 141302345244833) (leaf 473846227747)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 66527500755017) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 123710025162959) (leaf 121509793341517))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 4243763)) (.fork (leaf 69826572574767) (leaf 132507057627309)))) (.fork (.fork (leaf 56531679) (.fork (leaf 1104319288879598739917588643902) (leaf 4424161))) (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 55401045) (leaf 4522421))) (.fork (.fork (leaf 615) (leaf 139103053652125)) (.fork (leaf 114912724033613) (leaf 4309361)))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 141304358772929)) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 70926621122649) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 141304358985975)))) (.fork (.fork (.fork (leaf 54494462076) (leaf 645)) (.fork (leaf 4506061) (leaf 66528440279095))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 123705863938193) (leaf 57645927))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 4497955))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 129208120270947)))) (.fork (.fork (.fork (leaf 54876693) (leaf 4210987)) (.fork (leaf 137997233119347) (leaf 48934106603603))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)) (.fork (leaf 4489643) (leaf 140204578857083))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440531) (.fork (leaf 70926889607285) (leaf 124808194449539))) (.fork (.fork (leaf 134705812644067) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 40669405231)))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 911196408632676376074215096368)) (.fork (leaf 4522397) (leaf 57088803))) (.fork (.fork (leaf 66526426865737) (leaf 67627146567723)) (.fork (leaf 1208304440598833875861399470184) (leaf 56171187))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 87420906365063))) (.fork (.fork (leaf 443509318355) (leaf 58006419)) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (.fork (leaf 4587989) (leaf 639)) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 123705863954577)) (.fork (leaf 106114751766673) (leaf 16480616639220310139))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 4407743))) (.fork (.fork (leaf 46843117578) (leaf 4588001)) (.fork (leaf 448073278175) (leaf 130304007577645)))) (.fork (.fork (.fork (leaf 4522491) (leaf 121510330736837)) (.fork (leaf 51944013910) (leaf 87421443301511))) (.fork (.fork (leaf 629) (leaf 4210999)) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 16228362279233740827) (leaf 138004616012003))) (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 140204578889919)) (.fork (leaf 85214231765019) (leaf 136905372803301))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 111610833232003))) (.fork (.fork (leaf 53942691) (leaf 134705544077493)) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795))))) :=
  ⟨⟨⟨(monoC true 18 5 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)) (.fork (leaf 139105067163771) (leaf 95115071070253)))) (.fork (.fork (.fork (leaf 4596271) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 599))) (.fork (.fork (leaf 123709890928845) (leaf 91819355463811)) (.fork (leaf 911196409186092209084383756336) (leaf 4456943))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 1163737994057491022557568221270) (leaf 85218258313243))) (.fork (.fork (leaf 15935627749403353115) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 671)))) (.fork (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 4473301) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 123710025162911)) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 106113677910169) (leaf 470758843163))) (.fork (.fork (leaf 106114751766697) (leaf 67626341195803)) (.fork (leaf 69826438291503) (leaf 16476099295160590435)))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 463241732871)) (.fork (leaf 125909315919971) (leaf 4522465))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 97318390243373) (leaf 4407803))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4211047) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 435857973953) (leaf 121510062301261)))) (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 141304224751809))) (.fork (.fork (leaf 4243739) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 123709622067353))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56351433) (.fork (leaf 5218911) (leaf 54335955))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 70927023808625) (leaf 55827081)))) (.fork (.fork (.fork (leaf 43488321625) (leaf 85221614641283)) (.fork (leaf 136905641074869) (leaf 123705863905425))) (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 99513654550581))))) :=
  ⟨⟨⟨(monoC true 20 7 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912858317003) (.fork (leaf 132507191861423) (leaf 4489627))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)) (.fork (leaf 54431396159491) (leaf 55024167)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 58384727)) (.fork (leaf 4571563) (leaf 140204578398331))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 139103053717709))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53002939) (.fork (leaf 121510062301381) (leaf 4227441))) (.fork (.fork (leaf 467805692693) (leaf 141304358969537)) (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 96217938927759) (leaf 475322802985))))) :=
  ⟨⟨⟨(incC true 2 4 1 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923))) (.fork (.fork (leaf 43085619283) (leaf 53746059)) (.fork (leaf 54428711542787) (leaf 4424141)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 106113677893785) (leaf 40133315338245))) (.fork (.fork (leaf 99513654485043) (leaf 16223910910703919227)) (.fork (leaf 56711925) (leaf 47245819920))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606032564323) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 141303956185305) (leaf 58384695)) (.fork (leaf 72022508003331) (leaf 103915459813421)))) (.fork (.fork (.fork (leaf 70927023825007) (leaf 4440517)) (.fork (leaf 66528037642343) (leaf 128108608643239))) (.fork (.fork (leaf 100615582834823) (leaf 66528306044981)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303956119745) (.fork (leaf 757673105447744466510940487698) (leaf 62129856897103))) (.fork (.fork (leaf 16512158879041675419) (leaf 4276553)) (.fork (leaf 138004481728683) (leaf 4571545)))) (.fork (.fork (.fork (leaf 56498907) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 54483429) (leaf 114912858316945)) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 70926889590897))) (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 44025258081) (leaf 112711552966797)))) (.fork (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 91818415939715))) (.fork (.fork (leaf 4456897) (leaf 4243813)) (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 102814874558491) (leaf 463107498759))) (.fork (.fork (leaf 734096635537178628) (leaf 4456929)) (.fork (leaf 132506252353743) (leaf 4260217)))) (.fork (.fork (.fork (leaf 72020360470531) (leaf 65427317923927)) (.fork (leaf 138004481400955) (leaf 4243757))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 886434585716887172541300916262)) (.fork (leaf 4440549) (leaf 55417431))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 41743278143) (leaf 84122371432583))) (.fork (.fork (leaf 53188935) (leaf 4334095)) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 120406925860891)) (.fork (leaf 16512123694669062235) (leaf 4456937))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)) (.fork (leaf 124801751228515) (leaf 5014111))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 54628696190) (leaf 55810695)))) (.fork (.fork (.fork (leaf 4473271) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 139104933028021) (leaf 123708011454621)) (.fork (leaf 472235418401) (leaf 51132995575837))))) :=
  ⟨⟨⟨(monoC true 9 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 4407707))) (.fork (.fork (leaf 133606166782051) (leaf 54893079)) (.fork (leaf 132506252353681) (leaf 137997233119339)))) (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 4506027) (leaf 4243797))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 65428391780451) (leaf 128108474425541))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 4972590))) (.fork (.fork (leaf 123709890863261) (leaf 911196409186092210184164016176)) (.fork (leaf 112706183602245) (leaf 4538781)))) (.fork (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 136905775325399))) (.fork (.fork (leaf 62129722662957) (leaf 48933703852041)) (.fork (leaf 1208304440340565946931072008296) (leaf 460154348287))))) :=
  ⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 4571565)))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4465183)) (.fork (leaf 66527500738633) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 4374817))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 4555249) (leaf 123708011454623))) (.fork (.fork (leaf 132504104607917) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 4456895)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 95118829920301) (leaf 1158785629216065251710269030484)) (.fork (leaf 100615985504407) (leaf 92919001391241))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 713101823203226734181090525200) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 141303956250849) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 123709085573325) (leaf 931005867666333557035696324664)) (.fork (leaf 4456951) (leaf 127004935774343))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 140204578824415) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 441898509007)))) (.fork (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403))) (.fork (.fork (leaf 4506059) (leaf 1109252612881106658073752371264)) (.fork (leaf 881482221023039860632889884708) (leaf 55531042054213))))) :=
  ⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 4407723)))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 65427989127267))) (.fork (.fork (leaf 50064736314) (leaf 4588003)) (.fork (leaf 55237185) (leaf 139103322218709))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 4440477) (leaf 57072417))) (.fork (.fork (leaf 131403384938543) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 443375084243) (leaf 62127843434573)) (.fork (leaf 140204444672215) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 66528037642341))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 8 16 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 140202833862863))) (.fork (.fork (leaf 4489713) (leaf 123705863954585)) (.fork (leaf 97318390276241) (leaf 67626072694811)))) (.fork (.fork (leaf 127008827564131) (.fork (leaf 4538849) (leaf 447939044063))) (.fork (.fork (leaf 4325753) (leaf 103915728511021)) (.fork (leaf 4440571) (leaf 42334217674757))))) :=
  ⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 92919001325703) (leaf 130306155323469))) (.fork (.fork (leaf 67627817787491) (leaf 851768033450251791294591041560)) (.fork (leaf 141304224686305) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 140200686117047)) (.fork (leaf 445120127705) (leaf 127005338443943))) (.fork (.fork (leaf 58219437) (leaf 136904835915945)) (.fork (leaf 649) (leaf 139104664461493))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123708011454617) (.fork (leaf 4571571) (leaf 577))) (.fork (.fork (leaf 4563499) (leaf 4522395)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 138005018534011) (leaf 97318389293101))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727732084829) (.fork (leaf 134705544192197) (leaf 117110136348821))) (.fork (.fork (leaf 4440501) (leaf 121510330736797)) (.fork (leaf 4260209) (leaf 141304358904033)))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 86322064891931)) (.fork (leaf 1208304440598833875863278780520) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 106115557138605) (leaf 46173003905)) (.fork (leaf 141302345474265) (leaf 443777786579))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4268551))) (.fork (.fork (leaf 4555261) (leaf 66528037642313)) (.fork (leaf 643) (leaf 53762445)))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 4440525)) (.fork (leaf 138005287166179) (leaf 123705863938201))) (.fork (.fork (leaf 57629541) (leaf 4465183)) (.fork (leaf 18144022454287) (leaf 464584073995))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (.fork (leaf 54843921) (leaf 737863646672391243276268879882)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 118207768879239)) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4276569))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (.fork (leaf 62129856897071) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (.fork (leaf 1105924) (leaf 1188490447982663666200514658400)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 85218258296859)) (.fork (leaf 48933166964745) (leaf 136904835899561))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 657) (leaf 33538661785629))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 101716973625397) (leaf 39729766433))) (.fork (.fork (leaf 138003676356763) (leaf 83022725570691)) (.fork (leaf 66526426882121) (leaf 16084282273381965851))))) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 123710025212121)) (.fork (leaf 442166977231) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 57842559) (leaf 72022508068867)) (.fork (leaf 130303738880045) (leaf 141304224768221))) (.fork (.fork (leaf 70927023824959) (leaf 4506053)) (.fork (leaf 118209782161559) (leaf 42548682827)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))) (.fork (.fork (leaf 97318524526761) (leaf 136903762043033)) (.fork (leaf 107211444477955) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 72018749857795) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 125908377247941)) (.fork (leaf 1198399711211152762293703704676) (leaf 4473269))))) (.fork (.fork (.fork (leaf 52232641437727) (.fork (leaf 41206341687) (leaf 114912724033677))) (.fork (.fork (leaf 4292977) (leaf 105014166282395)) (.fork (leaf 57236277) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))) (.fork (.fork (leaf 103915996946589) (leaf 689)) (.fork (leaf 123709890961569) (leaf 113811198713999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 4588029))) (.fork (.fork (leaf 54225993848) (leaf 55794309)) (.fork (leaf 43433863667727) (leaf 43219853397)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 66528440279127) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))))) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 4440491) (leaf 139105066770555))) (.fork (.fork (leaf 130307766132963) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 123709890928797)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4489629) (leaf 467537224469))) (.fork (.fork (leaf 85218258280467) (leaf 67627146567755)) (.fork (leaf 673) (leaf 4506029)))) (.fork (.fork (.fork (leaf 4424189) (leaf 4538837)) (.fork (leaf 62129454227529) (leaf 455724622579))) (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 123710025097375) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (.fork (leaf 132503030833321) (leaf 67626072629275)) (.fork (leaf 136903762026649) (leaf 107213323526147)))) (.fork (.fork (.fork (leaf 4243787) (leaf 102815008776219)) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 97318390046765)) (.fork (leaf 4374829) (leaf 4276583)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51809779796) (.fork (leaf 56630687899719) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42145980485)) (.fork (leaf 114912723574861) (leaf 57285435)))) (.fork (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (.fork (leaf 4588009) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 62127843418129))) (.fork (.fork (leaf 100616656707719) (leaf 476933612333)) (.fork (leaf 140204578889951) (leaf 96214717030447)))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 123708011454609)) (.fork (leaf 4440523) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 48453926946) (leaf 55530505183301))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 450892194535) (leaf 1049843277505555235159850156072)))) (.fork (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769))))) (.fork (.fork (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 4325685) (leaf 138003407790235)) (.fork (leaf 112706183635021) (leaf 4407791)))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 57056031)) (.fork (leaf 15940131898786537499) (leaf 136905372803241))) (.fork (.fork (leaf 136901614280873) (leaf 44964896879)) (.fork (leaf 44535523156041) (leaf 4440533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 140202833862871))) (.fork (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)) (.fork (leaf 88521357598865) (leaf 57465681)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 4325683))) (.fork (.fork (leaf 123709622493337) (leaf 703197093815532109814848192524)) (.fork (leaf 16480603444543774819) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 120407060602907) (.fork (leaf 56548065) (leaf 4374801))) (.fork (.fork (leaf 4489697) (leaf 54663675)) (.fork (leaf 4276601) (leaf 72022507954179)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)) (.fork (leaf 4243837) (leaf 51407077454))) (.fork (.fork (leaf 4473317) (leaf 4571573)) (.fork (leaf 623) (leaf 767577834835412069279418597398)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 121510062301325) (leaf 141304224751841))) (.fork (.fork (leaf 123709622509781) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 106115691372719)))) (.fork (.fork (.fork (leaf 42686259806) (leaf 444985893593)) (.fork (leaf 44535388905489) (leaf 58203051))) (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 4587981) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 57662313) (leaf 4473267))) (.fork (.fork (leaf 140203907735727) (leaf 4440475)) (.fork (leaf 464852542219) (leaf 48051224604)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 4243795))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 140204578660475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889607261) (.fork (leaf 61029808365639) (leaf 50601672770))) (.fork (.fork (leaf 134706081079523) (leaf 99516339658901)) (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 911196409186092210184164016208) (leaf 4571549))) (.fork (.fork (leaf 57105189) (leaf 141304358969569)) (.fork (leaf 4407767) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 69823216672815)) (.fork (leaf 113809185431687) (leaf 443643552467)))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4489725))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 123709890896077) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 88521223381137) (leaf 57613155))) (.fork (.fork (leaf 132503030833297) (leaf 136904298930329)) (.fork (leaf 4432411) (leaf 4374813)))) (.fork (.fork (.fork (leaf 16228415060087103611) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (.fork (leaf 123709085556881) (leaf 137997098901619)) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 70927023825015) (.fork (leaf 52212482138) (leaf 56630687948871))) (.fork (.fork (leaf 118208171548823) (leaf 437334549187)) (.fork (leaf 713101823203226734181224742928) (leaf 121509793800269)))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4407711) (leaf 4506031))) (.fork (.fork (leaf 141303956250817) (leaf 123709622509721)) (.fork (leaf 76425118900227) (leaf 69826572574823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 4260169) (leaf 138004481728715))) (.fork (.fork (leaf 4538777) (leaf 124801482776611)) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)))) (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 62127843385361) (leaf 100617059360903))) (.fork (.fork (leaf 58399683) (leaf 11545476112387)) (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 655) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 99517816021045)))) (.fork (.fork (.fork (leaf 583) (leaf 83022322917507)) (.fork (leaf 1223161534422098876556561989742) (leaf 88521223397517))) (.fork (.fork (leaf 56908557) (leaf 4424129)) (.fork (leaf 48856629288) (leaf 46734143692805)))))) (.fork (.fork (.fork (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347)))) (.fork (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 4506001) (leaf 101716973494325))) (.fork (.fork (leaf 593) (leaf 4276533)) (.fork (leaf 138003407855771) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 16079778123998781467))) (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 141302345244833) (leaf 473846227747)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 66527500755017) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 123710025162959) (leaf 121509793341517)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 4243763)) (.fork (leaf 69826572574767) (leaf 132507057627309)))) (.fork (.fork (leaf 56531679) (.fork (leaf 1104319288879598739917588643902) (leaf 4424161))) (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 55401045) (leaf 4522421))) (.fork (.fork (leaf 615) (leaf 139103053652125)) (.fork (leaf 114912724033613) (leaf 4309361)))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 141304358772929)) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110)))))) (.fork (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 70926621122649) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 141304358985975)))) (.fork (.fork (.fork (leaf 54494462076) (leaf 645)) (.fork (leaf 4506061) (leaf 66528440279095))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 123705863938193) (leaf 57645927))))) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 4497955))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 129208120270947)))) (.fork (.fork (.fork (leaf 54876693) (leaf 4210987)) (.fork (leaf 137997233119347) (leaf 48934106603603))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)) (.fork (leaf 4489643) (leaf 140204578857083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440531) (.fork (leaf 70926889607285) (leaf 124808194449539))) (.fork (.fork (leaf 134705812644067) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 40669405231)))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 911196408632676376074215096368)) (.fork (leaf 4522397) (leaf 57088803))) (.fork (.fork (leaf 66526426865737) (leaf 67627146567723)) (.fork (leaf 1208304440598833875861399470184) (leaf 56171187))))) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 87420906365063))) (.fork (.fork (leaf 443509318355) (leaf 58006419)) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (.fork (leaf 4587989) (leaf 639)) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 123705863954577)) (.fork (leaf 106114751766673) (leaf 16480616639220310139)))))) (.fork (.fork (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 4407743))) (.fork (.fork (leaf 46843117578) (leaf 4588001)) (.fork (leaf 448073278175) (leaf 130304007577645)))) (.fork (.fork (.fork (leaf 4522491) (leaf 121510330736837)) (.fork (leaf 51944013910) (leaf 87421443301511))) (.fork (.fork (leaf 629) (leaf 4210999)) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 16228362279233740827) (leaf 138004616012003))) (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 140204578889919)) (.fork (leaf 85214231765019) (leaf 136905372803301)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 111610833232003))) (.fork (.fork (leaf 53942691) (leaf 134705544077493)) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)) (.fork (leaf 139105067163771) (leaf 95115071070253)))) (.fork (.fork (.fork (leaf 4596271) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 599))) (.fork (.fork (leaf 123709890928845) (leaf 91819355463811)) (.fork (leaf 911196409186092209084383756336) (leaf 4456943)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 1163737994057491022557568221270) (leaf 85218258313243))) (.fork (.fork (leaf 15935627749403353115) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 671)))) (.fork (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 4473301) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 123710025162911)) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 106113677910169) (leaf 470758843163))) (.fork (.fork (leaf 106114751766697) (leaf 67626341195803)) (.fork (leaf 69826438291503) (leaf 16476099295160590435)))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 463241732871)) (.fork (leaf 125909315919971) (leaf 4522465))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 97318390243373) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4211047) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 435857973953) (leaf 121510062301261)))) (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 141304224751809))) (.fork (.fork (leaf 4243739) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 123709622067353))))) (.fork (.fork (.fork (leaf 56351433) (.fork (leaf 5218911) (leaf 54335955))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 70927023808625) (leaf 55827081)))) (.fork (.fork (.fork (leaf 43488321625) (leaf 85221614641283)) (.fork (leaf 136905641074869) (leaf 123705863905425))) (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 99513654550581)))))) (.fork (.fork (.fork (.fork (leaf 114912858317003) (.fork (leaf 132507191861423) (leaf 4489627))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)) (.fork (leaf 54431396159491) (leaf 55024167)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 58384727)) (.fork (leaf 4571563) (leaf 140204578398331))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 53002939) (.fork (leaf 121510062301381) (leaf 4227441))) (.fork (.fork (leaf 467805692693) (leaf 141304358969537)) (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 96217938927759) (leaf 475322802985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923))) (.fork (.fork (leaf 43085619283) (leaf 53746059)) (.fork (leaf 54428711542787) (leaf 4424141)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 106113677893785) (leaf 40133315338245))) (.fork (.fork (leaf 99513654485043) (leaf 16223910910703919227)) (.fork (leaf 56711925) (leaf 47245819920))))) (.fork (.fork (.fork (leaf 133606032564323) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 141303956185305) (leaf 58384695)) (.fork (leaf 72022508003331) (leaf 103915459813421)))) (.fork (.fork (.fork (leaf 70927023825007) (leaf 4440517)) (.fork (leaf 66528037642343) (leaf 128108608643239))) (.fork (.fork (leaf 100615582834823) (leaf 66528306044981)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (.fork (leaf 757673105447744466510940487698) (leaf 62129856897103))) (.fork (.fork (leaf 16512158879041675419) (leaf 4276553)) (.fork (leaf 138004481728683) (leaf 4571545)))) (.fork (.fork (.fork (leaf 56498907) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 54483429) (leaf 114912858316945)) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 70926889590897))) (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 44025258081) (leaf 112711552966797)))) (.fork (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 91818415939715))) (.fork (.fork (leaf 4456897) (leaf 4243813)) (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 102814874558491) (leaf 463107498759))) (.fork (.fork (leaf 734096635537178628) (leaf 4456929)) (.fork (leaf 132506252353743) (leaf 4260217)))) (.fork (.fork (.fork (leaf 72020360470531) (leaf 65427317923927)) (.fork (leaf 138004481400955) (leaf 4243757))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 886434585716887172541300916262)) (.fork (leaf 4440549) (leaf 55417431)))))) (.fork (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 41743278143) (leaf 84122371432583))) (.fork (.fork (leaf 53188935) (leaf 4334095)) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 120406925860891)) (.fork (leaf 16512123694669062235) (leaf 4456937))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)) (.fork (leaf 124801751228515) (leaf 5014111))))) (.fork (.fork (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 54628696190) (leaf 55810695)))) (.fork (.fork (.fork (leaf 4473271) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 139104933028021) (leaf 123708011454621)) (.fork (leaf 472235418401) (leaf 51132995575837))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 4407707))) (.fork (.fork (leaf 133606166782051) (leaf 54893079)) (.fork (leaf 132506252353681) (leaf 137997233119339)))) (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 4506027) (leaf 4243797))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 65428391780451) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 4972590))) (.fork (.fork (leaf 123709890863261) (leaf 911196409186092210184164016176)) (.fork (leaf 112706183602245) (leaf 4538781)))) (.fork (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 136905775325399))) (.fork (.fork (leaf 62129722662957) (leaf 48933703852041)) (.fork (leaf 1208304440340565946931072008296) (leaf 460154348287)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 4571565)))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4465183)) (.fork (leaf 66527500738633) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 4374817))))) (.fork (.fork (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 4555249) (leaf 123708011454623))) (.fork (.fork (leaf 132504104607917) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 4456895)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 95118829920301) (leaf 1158785629216065251710269030484)) (.fork (leaf 100615985504407) (leaf 92919001391241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203226734181090525200) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 141303956250849) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 123709085573325) (leaf 931005867666333557035696324664)) (.fork (leaf 4456951) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 140204578824415) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 441898509007)))) (.fork (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403))) (.fork (.fork (leaf 4506059) (leaf 1109252612881106658073752371264)) (.fork (leaf 881482221023039860632889884708) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 4407723)))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 65427989127267))) (.fork (.fork (leaf 50064736314) (leaf 4588003)) (.fork (leaf 55237185) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 4440477) (leaf 57072417))) (.fork (.fork (leaf 131403384938543) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 443375084243) (leaf 62127843434573)) (.fork (leaf 140204444672215) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 66528037642341)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 140202833862863))) (.fork (.fork (leaf 4489713) (leaf 123705863954585)) (.fork (leaf 97318390276241) (leaf 67626072694811)))) (.fork (.fork (leaf 127008827564131) (.fork (leaf 4538849) (leaf 447939044063))) (.fork (.fork (leaf 4325753) (leaf 103915728511021)) (.fork (leaf 4440571) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 92919001325703) (leaf 130306155323469))) (.fork (.fork (leaf 67627817787491) (leaf 851768033450251791294591041560)) (.fork (leaf 141304224686305) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 140200686117047)) (.fork (leaf 445120127705) (leaf 127005338443943))) (.fork (.fork (leaf 58219437) (leaf 136904835915945)) (.fork (leaf 649) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (.fork (leaf 4571571) (leaf 577))) (.fork (.fork (leaf 4563499) (leaf 4522395)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 138005018534011) (leaf 97318389293101))))) (.fork (.fork (.fork (leaf 68727732084829) (.fork (leaf 134705544192197) (leaf 117110136348821))) (.fork (.fork (leaf 4440501) (leaf 121510330736797)) (.fork (leaf 4260209) (leaf 141304358904033)))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 86322064891931)) (.fork (leaf 1208304440598833875863278780520) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 106115557138605) (leaf 46173003905)) (.fork (leaf 141302345474265) (leaf 443777786579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4268551))) (.fork (.fork (leaf 4555261) (leaf 66528037642313)) (.fork (leaf 643) (leaf 53762445)))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 4440525)) (.fork (leaf 138005287166179) (leaf 123705863938201))) (.fork (.fork (leaf 57629541) (leaf 4465183)) (.fork (leaf 18144022454287) (leaf 464584073995))))) (.fork (.fork (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (.fork (leaf 54843921) (leaf 737863646672391243276268879882)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 118207768879239)) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (.fork (leaf 62129856897071) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (.fork (leaf 1105924) (leaf 1188490447982663666200514658400)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 85218258296859)) (.fork (leaf 48933166964745) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 657) (leaf 33538661785629))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,2432231888811823130,868114404279976009485094940,3961659608259595000986059673650,127596536630518583353,24056914305658166284348,8451416384296620163979120704,8451416384296690532723298370,559878120757257931113495510918467682,147384471661,109803245678,8212023098997335974059544695,4476666848432088471460022194296,36775956601,38923702394,40534511739,43219193980,44830003325,49125494910,51273240703,52884050048,54494859393,55568732290,56105668739,56642605188,57179541637,57716478086,58253414535,59327287432,59864223881,60401160330,62548906123,64159715468,64696651917,66844397711,68992143504,170744811665,7933077041465602528099012754,7959673704645029549295374483,1901354979477,1907260625046,127989809984170758296,15624128417435811,15575371702440100,1038482444534174224814247,8451416384314775299976958147,303476245283290184458277064,65443329058143235851358277046480,1761687081169,120541450451,120540664021,1439801270833192475938840372119165069064391943890276574,146312696031,150605435105,148996395236,145238757605,133428187367,146312433896,147384996073,32535322501045829548723421497921770,281811264703101614960239757234191732973,129132171504,133426352369,114098213108,88065688506734300762017215771376346345883749060860,534159391467474213483543551868506368,118260847290719539458,103009051139467647226115,121467608145554379017,281815159004974887521045105129060307211,244597424051107799771622916636940865805,252573684006177816238196290913606439182,8153984033592630577723019537,4482700129461215894136961126892461297939,265865153430275555696232120871325012249,148461097242,146850484507,150606221596,1840079802653,3644632100508856551023087980839,15324652449206571,1797660381486,1803565961519,15320253865824560,1031704150026294503215414,145237709114,1798198038844,1798735696194,150605697347,148997968196,126769088193474859334,1846523040071,1852427899209,121503641340619854154,1834710438219,15223485031092564,14634074856264021,14682453367886166,1786386157911,145239019864,281811021314183953288591506789509632345,337644682622688423273093138116352282970,121467801659600867675,15421421283807581,15131114779873635,69235813989854400959545846600037,119089606531404501350,126764729727234609511,38682501290526603175637321275183071092642157,4721985020816235739213540194724495855985,3268289863133344097525284802930,70581075010332554258768285503862,1051739546661867618931066,567179788214572678761046820105851266,3693336544184603012,423416291194941197707816867597506126676194572375528608274113383606788427616650,148995608971,148458738077,114098475422,147386438047,69927305056287634861903425376673,311059716959742275538589418610991174051,122296565148254540197,127161046494980149671,1051739115552189626388904,8398524109233535368553402793,8345329897430965788102201770,8015285768086828388095988139,126372767029025149356,8068479389593587609841537453,8121673306248252010939912622,8148270264575584211489100207,27585295333006009325259093646643632,305740289611161949215212099532488085938,38682441475266792854423040603865357403099580,4692738435204877347167925724912043528642,1051738754028333201691084,128386126751916298703,8451413137669663191098036690,45110495644783211040979675639321044,38944454999495923014058473184825816,1041729071504341245628891,121503834854666342877,39025891611976700758224191554064862,319034273459795795980923271567020921312,126764681347112178145,123918058929422537187,4971874301383395579727426818532,8451413137669733559842214374,244591987909763624186192053007472300519,150607008232,127161042247548441065,3367337155829698736964179202538,68800059097207241285037682954732,4736606528769869814110629977566932472308,2439272292007333915841851488161085662433782,69235813985132034476676201386488,15527371394191867,20402606588,8533844405090736984523903485,1870148243966,41701882138592389337209745530753535]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2472910175608684518140222006925642795440591436925967732156150285031197056893007490442217825130291234735175215954028507610146305597032324598564452841468441147683205414452149717524406444497986830863833276017304003735044925806819745390121176723502299376257258441956018840240155805081234384985905107845689205518872849677349901603695474860677346276836206386199268199101850811369778248707140017467194787419591245719336700797706549058892157436846423398885564964003585118613422092828199910019426356762830781564420098476712712077535832520065662683569122364123284214142552283257245296813061304597856662863028388411132712544537075510530297310344764725964379406995132540652463243154676190669908675067336228729829430978303646853715825355614995663394846917905770806170865895658202117299174292920680882218080844803373995085956843421101387580481475735848046425534922778186715775591114677126026435135761166055286982744703498325256875087812740008942591074163659903280755527063501389011893427929212257494155614457532439377735531928060903774150470576214309151575843609282435989549830613699575008341356418942336873880939853424120596655824340736373586472884521308236429248911926452883701925569769632019853891899792834852821753187221096470242157039589348856955696637692026161231664389785468312694988112733319216264617947106563314798721590353420953572855828966946423842448131541598666014959972250637049652725077896092689570601889864151984050529943836625842699959245657950946235449352864414506891799586493336915487762795211566354602463712687164231111141480247686784817333411264162353924779525288251784696748660519707380150150778936740914051834696659560751943703166496401066094560402086384706248347093546559205572023140106086076560929533542715475047945281453156044966065392130546803583834779971075992196263092391811644285633660048594388446129677190024865810603811671457257528419978388265950430650776084111691437691056886543215318141511059739538266861171616448370458757612922695731717575705912147265586875772524840417110818680393596776709019346110538722413165278158461472475770560605865256727493022376480734899507754660592940578278461491588005347344135641253670813687450111299704397435390325504420686116897731341716613981650856511109594718210986303726442570834522113811106361205909096661927754191198934517792453154488944301274971665280779611010442317141546866230236855660828991149327381594645733891548179545925140267513605146430907555265574567375217543609810192523954542987258237063637274926371163243474284947562557140927030099595290830761494804772702844441953413909791623086063313838179939999778618554897469705219620451007288220486713502038643272366972250306863888295393650365554803293745349592367256275178252172850036022767286064404048544483494700387593085080637900160421732500446128971277506106223203155409382298312063979635447807188016855048532086758796483357452828621090677241814973036435287015216911201661838320920457598897904006420037078426973819972129870957398788300942462148627271070419913762603369412913875247013033868997104933159412041273184924616148919932714113237368943355166901472914272976528457410826235175280979254604543982289582028340415392982845046023761159766172073895786383162972966844572252721167833084143565222526130233000442144764530312103308250017699975360538947230554585178420724830134389355324594972587498714735474885833648252179643113823438351573979726670156694916128852490907618326157991634612336590868801630530015369917496701869233601250256253040040495764418354088073082326663290187300145530417130294935892989179587239598317184615210)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [41945271053836209382297112546185728,70581075010332608579074835452422,15623750214062602,120674974606304743955,69235813991036703948119510979096,70525661661023181162414181553553287766111602086432,4736615763168766612058005986942802563618,120540926500,536111811079940007013705143766061606,133427139111,93181479624075225660707078188822138465730928054829,14730843690865198,721432659414742996290029622703245380099675493947675186,135576195638,69235815202176403069772645077560,69235818830280045900932190638651,147387617863,297765327136073585753056527721607205450,2439313500914829728055489241521398810153550,43893531317140859200334999466349136,297767761025218769955777777254577214035,15623756119839316,76006292801014731719675900597689718104484476097111,329669233399475295934678516137870135899,46710264415,148457951846,1038482426519775446143599,297762730957926503398663511738679300720,1798197318257,1785849221746,1845984662172,1038482372476579113144989,1845986103966,1857798705823,271180767448148981820602349381258842788,42269611266746657269405941041074854,14808364562631199524194012085828302203164725931,271180036934751020713509114522490376878,244597423456874819511891398246761239215,1031694024579704590013106,66770437136133599808167933481652,36843219267795362675362925625846749074657988,244597423595527730689330853911855600325,536106819702074830901592862167765710,2414409313834970652469633836065380655841355858285270,30506011840789485154589468643824345,64987088916301412103226778555098,3070233959825051595828614075099,8451637450077511537241461471,14836409692426976,67237149145333539506497916461064902861678645088995,67237149145334869059041965596307346540899144569575,4833217762395335503453115126504,4991683760158820886944415486697,25151445798269497118827035401327339,2432231873779438316,2432231880221889261,128386078372599272179,8156659550091542019687158541,559471521729299485353051075549172499,15276268031677207,8345251977951424170941322015,8318655609919902329097786144,8292059241888380487254250273,14735224557114148,283144549279841255679351079270186554152,9833197860365142662722582444608522269206364668666198790961,124314375698778886964,147385455413,559878120757249813249022404493906749,2308597880853466532602515460541891543831359,4511417586620039443307191430479691748162,3961699507091521129016755229509,4337971620718603565688125330246,4833217761362263787724288037703,123918058931033346892,4912455596463784758257938600781,297767842154853557047076794422966358863,225978739130287441632479847558395630420,303467979844908465599124313,69235813991036703948121926898522,8451637449356935600889205595,38682441475266792854423040459743572257477468,36347989608005851935649620457165661,34400759434139228051697736707478366,29857420400348812579478538015904607,27585869709377320450984302746440546,3723878398533908730527935632227,40891873363221060489675868710015845,37971156855437289494456716139041638,29857420399141067405525622757692263,297762730957922875883280830919040045928,297767842154857184562459473043582358378,9902581780405981551575732933939101596444889971,3961659608259324778411347678068,4912437462133768681051288769397,321692972949234104031969997296585806710,2693854246634682870958395888503,236621000826574076888484617188686304120,3644650234838908665829292249977,3644650234838872628229737812858,3644650234838908665822849799035,3307908780684086572791647114108,3723869935610413541557664486269,4991683760158784831759117456254,4991683760158820886948710454143,3070233958939589854893708088192,288462110706147077643479683010251002753,3723878398533908756920509666179,4654951976229964090230272889732,4753999269073784576075503768453,4753999269073820604872522732422,4753999269073820613670763238279,4635142517454610866996138087304,4635142516864261006841076126601,4991675297235325671585865274250,273838817444890227954842297307277169547,3723878398533872701730916668300,3406956073380423191238183490445,2852329916837526660237551473550,2852329916837526664635597984655,3961620920271913868842934473616,3961659608259595000986596676497,4833217762395335503445597885330,4575694797429831507103957062547,4753999269073820613668615754644,4753999269073820613670764811157,4912455596463820795857493037974,4912455596463820787054957564823,4912455596463820795857494086552,4912455596463820795851050587033,3367337155829644687171580990362,3387146614605051960202073674651,27585315112239720600590357585597340,4753961791930654664802059719581,27585275498158020602459598824805278,8041882136118350229939524511,14735242274247584,1810011362209,1810548298658,1834173502371,1869611307940,1881960846245,1894310384550,44785719597174923942692205560664999,44461201043516497215909049540088744,44947978874004137306083783570953129,44461379309302662587322272380752810,44785977091124784314196519618745259,45434994447018386152554990564086700,44786076203709068153779755927016365,45435113311025921607346067968168878,42837597963812599041367555294499759,4736722380576216223084564762222084166576,38803245693227757678421519636638503999542193,146312172466,146312369075,146312631220,44217812128272677170821682524656566,44217990394058842542234905365320632,44218069622222537542325996582736826,44218049870799285927118155486925756,44218168734806821381909232891007934,528804429274477479485345816635347905,139865723842,139865789379,139865985988,139866051525,2836760639152245844196677129530331121488839,42269433000960491897992718200411081,42269789607494636109080268566762443,138791064524,138791326669,138792113102,343623854507069263137482427995545342928,145238234065,145239806930,43893293574614250444038526504080340,43893650181148394655126076870431702,45515886342906384077954306606961624,45516064608692549449367529447625690,45516143836856244449458620665041884,144158790621,144159314910,2923809119218828284184321160968188180435936,43567685481380364176538565123380194,147387093987,44542588175880964269109152603313125,148459918310,148458935271,148459656168,148459852777,148460835818,44867027501375695995801217406473196,44867086978116139380684467528078318,148998231023,45029286778204909359192795416761329,45029366006368604359283886634177522,140939400179,140939924468,140940973045,42594209048568778996280188279067639,348940766490208926629097656236666721273,142014452730,126296249811261002748,126332283006326477821,8451717730740323177601700863]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2236099828873427697840457932088132992156631980128216383329728565131614438314468912347358207339802793748108602210854429464702006035574144633268380982455545804935485199955249175379786003583566183228179234498834255082274165371459814695237456366755148474566350516791624928840190784020043730438019297390744045525186401953799414436772522156608988539901045109913966512116196194974666759860709870776771390247060306472170519257322469652803508105100088269998940983340013268265134898146866725025410586141562234666803376968802507724630307215139035420031841701292257594008474365623165073313399470235671350316012787467468418261846263020770020162181722064472144132996382429290573728243814564927736146063953112737813778303825340695627113549729348196016769661781803385828790628786903308008199044848416157333297175079277237707500598111476060484465336569837139975095548907788451873058945877118167039513965770399083288217312480714335581795892697647365548983905919096876586835255251618186952436483805248579995033596120673410301314657984733264032244016956266390354577480720744642335923572149454240313751896156338223255021426593089112472343985421331605056686353455998213457106735474909030331260759415334696551771824798617877254761896564064690368176911151374582975516644343852526831705515827454250507098675523767109056186790783851369426414877457352397966534219032361454004295523393766701250281134840855811791917662117853668346172510528831139308254290886466906201165704977069005005705935881437615017615636052036052758691263710793477187155376386297447153980089654478090819036013885672141782437313506647075562416435666800822238515874950697128135409620133912792741655664114790710851463696779769868949418653448445450863444188585481954428089931362414575417932182469123352021077424766694090089035618963213679424126428867743632326417420207140628145929914527939002377291497627818855391300885998125251176952249272538402623591272904860562622881925315894018151720289244985964685290210794955507660580673730089170851777455895283649886944125206154592642788550804206322760587012000289976685480188134672183858460833730874124653531682782457196888097447579365000387591121382018808717850329679999064700512822583549533984265483683086105483880303190177863436846248930890330675604213418778610804221881946674906905902942746506149000731928657146979743590951694899259408352381892221650297174959441023965538450822166814514309837894483994513153558220813610234352843344017181516028076724731269196822361953724498134897385262856146813278460125091194479167522884436062820170082772608575074398191788322174636549458980300086672586039232369098783248857913289442858929345654581198747700019619633774211426858948322267388348652016314213724349120864241386846353022678193206476661421644455890657295731627849911299317458302894473144334691931735299782916792966582679738559666273874967923804219168193645820189065046867950677120552829711431799576605385676938470160950827906680724762513387223106294879284756973522272113158641890171807269708423063553789461057677251468345556354194179403237193050555643290853149478590618549152080906532867777672543771400260783384376779233624230735775847073734910078468117134963559483904825720258198409093668161031710404109508303329718441170193434667918980256581739742275299889127694082372589330390952842031207334202601825779334541272063477621393079485235301631520388659934463889791684710553478421501039743957581099898177454414291175326278100712534199592613879637778392213965394283134281492260578511892324403768505119650415718048805250792155745945715811937897642944988774089552605903012092277166411789869511669966100214773379239904763399664725258836919290207568803940536724938158988746849984700264073315301813907578904003827712146071194363854776141378057143688)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [69235813992955435547764557419520,558093268712135992523297119877665794,127989809983096886275,8615846824533484254498001924,123125280256248845319,554523564621892117937061686239761417,554523564621893003380777224298435595,124710789224084608014,125539504332078912528,125503519518209741841,125539552713275216914,4586521565253371375722615702271308928021,127125013299914675223,127989761602974454808,119053577583770801180,4391782442639717943107841208902993679392,7991968198422224904444122146,66314175145525175133471957423141,120711007801370219560,66314182399080092821248616272938,120674974607915553836,120711007802981028910,4451598676104735335811523324466564273201,8100778310805555430850565172,543652193074331871110774166021542966,4480842665706313744695550046441532658744,36472992052585609469737219363277668569781308,3049092192575986951805936803254530428998718,2967424424514961720574726897470906058249281,2989202495997901782236382872346539223782468,3010980567480841843898038847222172389315655,4476666850645913939685159310409,304413576891686011279253352534727824463,3961699507091521096030601090129,281815159004980933183323050765439997010,281815159004980933183323050757386933331,2308629782568803804637782431802339120911444,281811264752620426047860531181550572629,40080557174451183692190109838808151,297767842154864438560189090580207244376,36186334530542978556260243550868570,297767842154864438117377160818630595675,297767842154864438560189097180766671964,26773998937976510772478590708946013,40729594281769217737377141439009886,297767761342142300788023589052633584735,220661827365028850651958753277446886497,4912454387537766925862673224803,271180036934749811787599425701745005670,3005520094411442905564027346306787143685224,2983742022928502843902371371431153978152042,3016409130152912936394855333744603726451820,2983762629694529639861422054052716298441838,3005544026357473576047363135114132470994032,3049100169323353699370675084865398802060402,2983765954874533514385707160238499305460852,2940209811908653391062395210487232974394486,350930876480842275751744776046918571128,38803229741518084215638617454737763683701882,2967408469316297797656129390274429104002173,2967429076082324593615180072895991424291968,2967432401262328468139465179081774431310979,346278578495595070196581451335937365126,2836744687442572381413774947629590805648521,343619473387689757902320179812118107276,3054520755248058044302753289776961766134927,372868818605234967033006693439099180178,3021877579969678622293605116270857345143960,1388512248159575844715641113946952346637466,29856826167367814509814035403674780,271180767448147772599634829572731311261,10750206116544714448488429659591839153550267550,8609073220688910302936017921539738219964535967,10750184348445281331092560629594995633025979553,9278111914186125189591546844328878103845934242,51686558983757470423317488720398697104027657760684644564711106397311079588,32453905642403498421548423659656358,70525929286303105069512822392287519258239967696045,281811994919366157507995793282596869294,199138920914074981077034114235669564068797784888495,32534807445445820095348199389926576,8207632574555659469516999989277182159923975347,659893331653958006471979160826178525357322985371863069931754394805,6183161699317007378524621246236844685546866389237304326996909158079142069802172,27720473600272348760135100031605105433661095603979458430327222047783097549,4393631044447306821267556670860109386958,69909253375505328485190044751057,8533844406189608695457748179,167569943760169691355388315489388389642125687402751720527069,69691375927705657841269740213471,271180036964486970131713954655714940128,8207183557138646914501285089,536106185865892761024736409835115754,1051738321682768973370611,69451851455214804730135746548982,8615833542823685997053449472,8424816769656296485252338946,121467608145554380036,69909257002875334939249959605513,8615847119681389467405227274,68344497162750221343874805241101,29856974733472189069246165476152591,317876058045839865010221306329915910777189340432,4599141441955840374487616624550612145428,565232676908339335781865885956937008,4481356459755930396146809793182886368569,64551321932919614194987965715771,294727530660697443936856554168427346972708541759,294727666776302830563088600477441325378564101440,35977498385779124400027877814061264023950657,2308641084900990620323822835560223750755650,2308641084900990619114897015945594576049475,1051739150345117590459717,8534839054684247048303482185,536331471165347983907667657294452043,1017796322570415821774348220733730021187127873902843212,294727530658702790448706479212510936069841196368,5394935110573593478519119002736637102734289342815338763602,70580908382810644895949970019669,3383846881462420180824563228676348761434279229690983945593521900197231,1048517509072986083399025,559878120758468183801602772959040887,1393962083591657975272665940582864705295737,366887455121130308600791643515655132539,2989207147565264664949718650439538203858303,359576782283967649014792691971842217345,294816733641491566429422697041518065763058029958,559878120776602071095822210579633543,3644632099475280368362979759496,2439314167962716772951626198374783740024201,281816538684202956582497904739791148426,38944762012252738395109119047931276,565394975812547989158280073147684239,3010980567156293577258751758876491555902865,8424816769656296485252339090,8478009210553350222332925333,658560318515705160008296009703722559315198462221194647,112692685562221422453917425194896618833640752834509375247127964,22068053987224314990913578076607902,1041729107541934894618017,1048517509358860717888930,69909257002875335211928843457956,2415424210763712664900197061251545480655434357511590,8507248038050211569595913642,8507248038050141200851735980,38803245693227757678420338630653635521320366,29856974723800044138110248872809903,11245428567147088903118171043138317053384285117648492795518427174320,329669314529093158654852810641228862897,308768000409546273543840592496211931698878584245,69909260629505039838295317288376,297767842154853557047076814216054707641,93546855033423903343151994606576244304616682165691,38944762048520955705412350458697148,297767842154857184562441458645072876991,13756446302973850463474716114629110561622202650696199542210,570911811031784087508575155484431811,51427535058807914099621279434855414855743329600947376201012676,5437342174301557785908100208069,4763902792930310916362976630214,225978901399467791160198382917081765319,38803245692984348953718776250015560152552907,766340221607808317678741907752102808027208518245127629,38803245692984348953718776664379711219471822,38803245692984348953718776105847593370555856,2444734753725736317776385993259233131206097,2967432401262328474184094277154920304842194,2967432401262328474184832146917868686906835,5476859528357219325319462524372,570911811031785120832488057880516055,570911811031784087796805531636143579,271841811345797084241812953837407049180,70581019604872646338391249360350,70581019604872646303198287336928,2314066324828095947806450144005434138007009,2603980011265027247874289103612081790124677924918757,297762730888598233683335595109912679910,123917962174010103271,2308629782568803804637782431841925297608168,24665990914442893041162545829457291687306368489,111085747517962432178375463102555456231118549840726582411826666,9278160914847124103613942338420394472792659438,5546280894216463989604055258607,38803229741518044597930287319503132826179056,317876058045839864891368178683899636210820617713,36707063115275621959351566169146685707621874,64551321932919614194987965715955,2480176932105460650536326337691348284594528112973308,78929162243972122058729645125138743649533657093631]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 15397462421397673075797419148554994168298753221944332005917451665453167608090543665265319431643202178425803665851322447497763751928334331929595200866460718351310901681969699838572511818178048110324800013960448456079945950509617795055735681413928436890431749748541268296230201436371275351026953828527918777239772822538806503824162722260518044432599937799485673574045107193340984264463463592525780700396912749044519726325923620272177920411222361964005699550195073603271154609729207206448453916211806723996873430698457348133835002393575141908409451262544274660654583271939590255022238803690778565236264695733154615476995797941024527808377474613772333654409091959153559395524426050756214643311430504446437116352303859676318512208284807448083403289334155431090179453889832457586580281355792359077262162227509794012662724134447840677139042573103127561458536399900835854530965257606330848525354710135552980563364330358209030274641328270841361277008260910037918878297623613368412058244236859495066602375457770449262271689870071555716712823762793633928668135202004174566384142630878893987778889551312413695025332165747450498549008081684722314258601240191552619950779805341635503653925830494383151658006044300407848144878535185279343277308160648089142733515162598134771208274743463659339855285429342789066922495476911156840209916307914980046401267558906837171723419723237700930206996029269617318032796193238310558810853166508365354958188138499471171160287794008682053464502434530273175193186753045207191298448916990242452241323044098867907483252121571230075113399240813650901350074634997578516221799267444012812742905030248710296170334015755679571495439128320825769633554830742362229564075655677662802587981565756140682951433903316216787537279064254456683410887968726051469890488004131313322611198177500530971960373069330511448666423485639929500749752891757912111644025654825013954131878608870666497371938529603390123802563609192900563386965857950740896052218575322404396251133786577048123228336637181119239141810874305408867399162534134081939877702065572053158346595180821731518992786547123906120101188574168151039221629421971166707921265840891043752261937020712162476212382764426052802558576571622176423538278746969903048236348565114754218036661087821611530859774011761563291558333374727779727118298463600843570461666481440260802571493789323837435451455206651028888221905069824661325847670712537273889471288080457918210647252240999495003625404884795868232817300781238456985066041185302942748511485037883072970003143467067997474067701019167311489566164421919474420127993458128292974687876170866926384358671563957628155165928275153075963806757523661791209909738459524854832298381020451818388560518863638511960931779408421967166340125420354918508819252101300199641273793840296711924835009581732351931018648122368862900495375132115697951961878511132092954921833612257877962641416946025500730709559098585051791398427486830354531848015187186344307963823752401531802350931013573334826066626150407337767653122963767971388377837184187105825763837131499991872554775434023665981187573735235426978645352694230287649975448113109681336907007257537991838499085853907714952038664746768957996563122194446206644974913272143694174955897897468102814059440353156651744418866660788589711097608584384446219905266840833903340821596462108758843908756356737518183840620299121981154873171847960339613984462805380188728299935875483641533842455798134968090820511414668828255246651141397468879734060376413914024297905452526052633763534006916263869351180818487874438837829661)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [9634907500484796991928062791745024442418075136,536106195769413075307653264970978821,313862054662939795986257278021062068255519806990,4753999269073820604871717426709,78929162238536244981332957377750120760780532749850,1050912258384876745963869375185738242725404,40242836246230733993472114470327839,271180767418438420582623331999615292961,281811021314183953288591506789241198120,2308595886605814757216916190020372488525353,34400759436557670040780546606634539,36707063115356751597766172256314547610162734,3383846880056006077180755773319852096607883963427265065744306881271362,36429030089346940816746071636842051,20317609429012212009515594662793987676847850923271231054,2221506862812869276928591581545175930639951,32454083905769155516292615970756189,8609122225337674333951574607970674652257195616,568949567130793450269223302164747909,362231911494812392124038972763471189640,330331980851130362544312008465672574604,50021930196620957218560008891759213867010840393587260508083856,70525527829328071072456206125750720041275318605466,8615833542823565050775148188,5546280894216427952010943272607,536331471165347834514038716812334754,169747532535725767129959077152423266766460744728964442986153,1050912258384876745964016805034154018477738,20721134342739961807856332660207918306452727627778201267,123125231877737223860,646592081830620745672399137192118480239391419050759863,2308597880853466532602515460522100334532280,6101535240999477123354075722644039354787181838289545839909660454893032099813081,1372732979388072375824266871941022148108527314636876199816697562,2529435309217286371090800075641919739155993302505186,8451637450077722649916708592,24710450832753401565299430450716055372385064691,24309206231140994860516101056755233255442978548,93546855044315597540702737833491699019317717767928,28200850898289439280528519603065130039148091693574965273281568053703687684266750886119030757137,2308629783298970550369242567064440167208724,69235817621356081910089396623131,70580937397474190655024633321249,1897366488086045298635729687372278604577732597793065190383702172041741007139477299,2221485593217756065636497792787388205635380,8533844848983805534307718965,70580937397621764607614309734203,1344001663643647761019131606672297833674544067019380545,271177359656683338692977124710313367363,763329525647677168135634400165357559946643288877799239,302790409756199321462750874081383921172374198100,4480842665627085582181285708845841225557,1860304876242477933442474120970384705082980071804731204418248390988079830870169430,32453915545923812704590622852650847,80553924677041616943078183348073366783196692958853518541100897,24309146319506475017446964848461298367667738495,285804384960600704945160139231764879233,4736600849695190477954437376736152622988,8609122225337593204332505028066133956277573524,1022712426550571871016938440611848932406154159195102843170468080517624261939373187968403773334,29856974723795912049418941108754355,37451935249949212018399276176320704443750324,20185907669395317475013676685448999148990704952178481078,362234832528289651517136359332399618003,8523184647871660060526869648391819799434722861599661180773349903516809118304452663915850530706849137238924149863323629,28016649832828653900417878209891474867030307926788488371080917640125126697868284264975006013439]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6104822147902556847624616325303521835423328293034121240611182120151863135417982535788275004358807812706763134560734382081547201924009904177646359287603306423758552592878279559695931416857118320533268916922621344591350354972944724766924059863242118730485926933959689753265049071510978331375143320144349980516178801358064473777426573300547238005911041609723133491711224432493212375246918350947689049736157779964487757690591879083116482012568147907584137345822958380699816008532997164197792610640952802820158226565872667812175693470493083303222563067063605067854530777727160399883365629213957471557823847352537419164079236851462777577512523877254888752732892844938236683871040294235067441038439717702862481244857455615736640656238573834766188232804850895554369029840813961612409496183159952157699977278006176757421081565988186029871476881177984324660254992298973218140358428474588318043207171641773603604348200288531919020127733680804995029572019516617466650499404605197637668788293041564548899372392114462401000414927974766427347696314738453308650444283319556866721871505165965226926395741471800466419915458336387439856865335856687265741075220817687141968247045797060120396062935087919988423736200235895413899847727351642610095397743691333926862636109403769298564155452436764066568471162330552530995052471712104144796613739783025349091715949187473001709747529742835941273347048132797270762458897640886746562696524650666761952608889828649341867227400849107747422582201464304493969063954381737538122644149803035512265863132426388310067473651143993963850050991625457097038707483051814654326186756887322690526592035163822406524703092272867251904975114049455751538825585949014941764165035980327598515326238072896752328400036706068012766398189233108575136032115316914601495353241472934957058637623887279900901774409321703545730994623927044587892219328448656357839953952595729109539744697683118560145421089913560593947375816668437183155750970191878033936910029717890356764361003762928201032565343285531831322528968844570993050745286718411734273762866991135450710711658766822981243162106119628153356203465050941224165894855708027369269996219346975199873051669043438398304680373130977250546941469404443164046448345014321726474174939627758505702839866116716084781863246207697229076247460881510078046703666009175498106627273080775203687485524768903270827246571619023110011489251058182368330852202730710057913947369002142760646950387732964821863491229642987235847964715844751210391913537211625744265232352827458750909694698177763769620613320548434049401141353716419084846843995037132114047329580266262156948502157819852245885442792310118862042662884054604164378229599178386432446332733705485772462617729292392061532446303922189529122039528064690386955722823383329094972072768031818376611011841507213832767055316242560027808185618016008760639600641778699147504555010816457641547596124739639111019466973545305282640244278896801731799030255648023957203170345114772957180051731024463673712894743103213650562717817313661694105392463978970397403053241281542702005633323062880857401706454646229791125740428765838875296748467404281750513272329419832762009609359959900813896605523668226212703766064)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1043087262344461243819116490793527113010667712072266243098911138883025927886737626033194178575,227087114043296522059937497680371105820960295363877572680913855526055722194966,1050912258384876745963869231070550166870040,8073828106687545720126447846500142990609881116,659898153056634926764460675364199457749967191645405302810138286110,124841914665683830694652450145539475130307151759352975437388651964391069225115794419750965,40242836246231324739686424162867271,577745123977866449919271924361997419575657558409222234,8507037007568299095548762203,2221526136619016140598567471888444362070108,416363076201001368975247057946955156679270721958679512027591612517,128285187791122649653756601948897024167,80390663881311664796666471794736194827880965707946,1017796322570415821774185911929627829851608266529937579,4480842665567664460295587455649072650427,4446990139331046305493632948479,578199712603116866558250497722915072,2967419105087613117273942953059006972074241,4736724327786591513478630894235364530434,362234426592839871549865009257445628164,1040427758363174798428102798074845587581383404890873006857620332597413780172581477325221664636644316384708238874885,8615837084598515163938789638,367550121552175152984178522314863155464,5517642511820844988011980219492149593058951257044940593418,2749643709685561103958167148714574402918667,6277859095411165738428906736566172373154893040637814348044,1057562725047092685658784448010968793994149147733173677636610260183253160182556524407827448714182366920403318839569,2432231875926923538,559878120757253355600389289494288663,4453598765664889211439053914544022591779,128656660600580087624602808326940963417097518653620266615523249854083879956669857848921935231976311321721411901,20317609429012212009515675881577383887703612647507335489,570896480361783624690214555511232836,297767842768886324823196555219233151301,5467052735244370857320381159750,29856945022911246220119567628671304,297767274564311812705121484557294508362,3644650234838350151290476468555,1071090330323869965518695394197929015654293851863187138821451893073929658776985822921471688946025592331278225611091,8139956759090802884378670865537889083462598446391722024076553571367918749827461900434369167184922161151874987863415129,265863855385806542224169224209858533723,218009618266499769525369364722789521756,38803229741923663077021279540611655004494173,38803229741518044597930287319514127942457694,32453915510862602248077800548440416,4778408284619960873053278960127713292341363672294482702474710162914421597775121835254021720913398317443108728055659001519135627627,281815158975264327168581900466495166919,20742921027256411872955977547699229174990046990189001404225115742330370986284214407116101068911535301354667846651495674124754,93547300988429537395477800245157857901844151507413,20743062246510147033439881242267613935169768851460629298006404620629798710151601577389301076621109903918456750981607923489243,8533844848983537252933605852,4534716612285123629535791696086573930022830892831488104214396081808284552607875480701594971185351145730577528282738641214132820470,4736722380526687740442578940262826285562,4747269904266065003048247941458411452152055137330396055878854809796218131477948621101646730440440697133249138013214353058907134463]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3886463897474187043059325375926702340176879213353395764277108871100793415982927380438119729822558844455682939697656588617264185655489776299895250588100013190805507276961683554846025673281583241971676671149469706354479764856272453639404790812799922761822830094142109427324209327885891561427661469404331489879772348359071849320409606220418064560769271381557034304717747878497966103848340100965116778390244337973566040545377279065694354848162669149271106811999356657108280333251972574021660949293193774094226665088061102073918282060197172548140975730689604976399158507566123031337662598948424573307839127421969169387454496592616215556663455036208652622622613407438727488524955539340815688174541671860282502513443760457386098158632274867687005854404746424474827614267317277545067106055613434525040729742375717885729652861086320799921327965286468729725722295288840522770236266779006830348183154816718946140957872665803883922565396073225934230320325380496259942900109496825806318075819646216711520481567303229099660530524759591175846405703613799521444633440290159355604010913109408014565092332256105153607427016098978812496039756441102024722875693594739647614667478667050037446495306062578704814471775770529478038065508078980795305182232903918242009588699976946290022713118865081264409104687554263258450427547545811756355911440694049022360088013135935721826912726531387061644993443932266833034141241384817974375347568908946251672846554194497049633588888745165935031708326123137998952623287149825799685707075589986190292129935875204340333445279526951654738973951213549502293123404071252216239115497657564013059684822814959825153857702791573412433401427322382314665662237173894004731063984071104997298473313689811324538328123686841052454884128517789334663536297261149913049550959562992049804588576521857491897158667239274609524261790185657102576164676685753791494696963925175493141283494157245010385301697477050086661959190213406031529849535636010702963349377456972540531738864261277449716529783343661584077287941481255595649395549902375737229050637746836697091990193889928517463232952511608908463460768192744618698477981443674481209542140386483485176734361841600147090286842087814726460153645897973034647061417929710764679537149641915251867890500288216738268549779030004891751240633316152797382829936607354592611650560769161033168823116711768344971640659322939395757916712188701116102242669937915231709021443236924827732227974808810339589974967114147664367053781611889834949373937730612836852101299628981374655644192304707920568063661284747202188833117948634300802024876697431715397987432933710855724026155354396831304076165091371528601504181209693204412702322485948919599730184248944862576919507806039087093257900313572147406013181365188752364423718005571624439783296729090753181946494423240827000390067170519063921249309911592080576240573817733430062873189086985209595084547010224052857320460104530844052560425017567119810335940808067686423392802675942562533329529435616129830121211952179446196)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [38803245692984348953718776574292325509274116,30506001937268728167712695024097798,2439314165528827620513425747496708022999625,362233209648263652449639572422368467595,11419337386788289903666587921644752634421615273,766338759793916995195297696270913834044454679795047082,2439314162932590058354257566241443509443243,1312278362847324381236884788419064779250348,4736724327756878534389499069343697640109,40242836246230734317731287641004730,745381921771748464978691547244665941583890739371449022,1785934792839017549474671853320601696574143,14630377834236886753281142166630309551830833857,367550365178822037176870511019734178578,297767274564311812705121484555415460815,37731153547167944763926968703497021280795671454886356598320603662597710782773343625127360609882538663208275778521,572763808951891156921604470799703004,21238955110708687380619041906533827350191149443525793848791812622246695480742409343675397551481243780224906666702345997491169,588906808039405013544253424027047785630447235175563318946478990955635690664454121161751949500469736301446506953520867421821924,8690642723121028804251790689645607882504369028635850033062009061928025565507712583161995595619927067455737838801361893,294861819739838949280120990842162060450134334438,19781855449006860059432153504003561912835917044115151847,70294111195807987918768789922954662829901280150878896328421324805261302225579889273499975891592332525997342623714819283944,368942857983489192410370102215510230938269928206172158456750195488767301863747407243082465574787038464551125493676700667494898665,375035149791860123498310953694340248841328505764370974173677518786016225635781252606207409338199454529706526103699315937626921962,3022381925430741795655898648171870962611607295260616595496071619867941089657693951293592512196384959637018590962374697239574084688875,3105562016254366241443251073696163473714700407521891092751186007286379728891862719984791744379509146979940327291216804394443309423596,3061199301148433203689996446749874134459717414315878027548458333996545787966972710016152153881842913730382067915834347245179722898413,370973621919612836106350386041786903572622787392238430362392636587850276454425355697457446829257843819602925697017572424205573102,294861819739838462502290503202071885714492857327,366235172735324334149063057113808000759132782624750462582560274023323335742843475970582490568825964657815391889222204991880666096,373681307167777694367657431143489133751759932973660126236582558053294242575329286969957421835218917626338659301472068099819805681,379773598976148625455598282622319151654818510531858941953509881350543166347363132333082365598631333691494059911494683369951828978,1071090330323869965051427856248475375264595852687292325891046857732954944528107454730642656366862971386765154294771,8663553843824311621937507705390986013688543316834659998651102112226818899653110106496270237565767495854410571377122292,570245937173771771099262120572378095883868407605638960533864004176998240076174199849527025762197662067902890470148379831802869,37572784663285785039942471425247932521978870,581468334650777202305463063962359321962663784552729142347621940184492632469550501139687598701612686972127622969872190724479991,23366871025121762210432779341536249,29856974723800044570451415052884986,766326700130482525268678488385606383300351051720039420,9144356443656021514225899299687274669345348607]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 182623808044629201666678921611417700238176480532622768994116235234090319458288622545573836789014077256425987239830841483802816305602754799132849190945431576507381823218682682096099155603231170102172506856807123484319707799429057686010695252573812662317149237248087726554961624724428614270365530059386442046702990915191017318877947539666368584051581489664501150667369687062427434434107123060577505730634761090230275727332239131171028301243492083755993086010519721239427299604666878818690480629975820553954680115468378316843609733424067461308963316406080576290316764662226312483711603237619397738386285688451866518027920419787997473534940409113618755067144727690464414659287619435862592114388473550650425497042473372227020070059827781683276653765217869120562134695998657256221854204212229592940159250576538547988509543043037455039769477748995721385656065886524936959396510013618057051515448290318937704477993095422993469681437377799288503723881435488210192757480640960762563069048933850021473122295968667799803212186555359107321939905127134085827329803584841551625651502225919924410703767657091657393625237821511523454274185034593639713932760301902164804060555326917216975965857290075123130623372340152777341197387863077837749237445328376681116733739962458138807735181074494896017950680077483298304937463616386368812748844542877048512698547299767737865760804265466318217758027373162026161113223237107281835944675642957511156683086107264662326793203035375742364786274506179740825087900143205258715101054468011334219189155165864907836915238437048012605311224387409763450615111035893068888405730201415553089773907309304666363903318472562713625603296378689456271145149132518776937807016297795688116146910755494571520093521970410618491134317676907115339351291591736892621678603196017830286627374150433239497743861509328829582904511728762254848434785653238952685501413044029161418623018344569714462891364099731560358640891902953837249496134398169808933116082837157997157569010155812336602792864798283694050580600273418775964353276032868210234195256847869091393301228872752854581601889764817740984574494145501661969220996570620202009708844334520526797725607845217646729345871944879581483335605298097401185633124701311622382905486508114003905848312607239774668687321559317770852425043772940713073363484830783479722803208458329504243583067515424013244097939521807381648662548624866315975293267085946447882828015844239581671531731015850109112239247926916077354884448994712426951655602290948151241965792083123124694648505330807783369636449829913472050038952765110358110950755428176965381019597292660482960976396199064598905457487221887516960989390806309699389671256779233213896909006305142656509138079577382651487649723470321914335762782856952166347620815044683904594181853880856227671653296924532894033415996525462753365884834838693134486525352959441040973568159175061382670235599928588026597200321174692992501270380574439352120457860549465773922561418368148725)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28272963882778205114601128186436469010245908616942985019945319237927410688,27585315107403574456169878897957889,3644646609242095474844290685956,1354653332519967716377933132051900253568992336803495342707416074,2463368503631960425513756450313041809813645417356302,570245947289005549329907330849637921592611764128453276373665392613871163439020065282565851400064541893022014450989619468147740,35992595757355279197165471851247510325664798,1038482426398829167844383,4391782118101368126008310622396088425505,34400878286054996355003299541556258,362235157135993127840170233060392803363,36348613544293647046421249882332196,69691383182590831029883487755301,281811264752619217122040870372619066406,3723877189607999041707190262823,297767842471780715394705284837880634408,29856974733472189069246165207653417,2532094851959754307276258204850717659340004360591761261917883011427762024692767108640015586064594122182093515205092940843,1050918240397635589228058185174552110177324,78929697489089446493202874525394299325316730723374,659898153056634926764237640688295488628917325199650208854515817519,362233209648263652449639572424784387121,1116254448688469282808046657394658097765426,11419293828651806340417814676939904664635186228,1393962083348150193603015755314243567000629,27720594975988344978019713341515456845696363917570279337163175709941537846,126764632968600558647,69017936546041208619382311558200,2989207147565225049659240118405368676785211,26773998929514030035090420015406141,2874825740861632717858489833845911640448063,2836714115766487609950591877813553600764993,2967429076082324593615475382930757362555971,3010985219048204716938787332682023693622340,3054541362014045234644208043032268173384774,2814930727371564408624263551956179493166152,34401264523347253393620483181911114,4912455596463262281318677257292,8073811773133933515080201604500791545171811406,1017796328190263517451947214265233930009062609401257042,1017796328190263517451947144930920323470850181652651094,231612120127691076493496731993284520240706324016293755650923127182621720550487,51427535058807914099621279434855414852116256994198309324037209,69610099753108607077657971557437653307282332934553855723934343237563280344582034238549823109053746740021379322740660608097,320710428232214065009620301541840442885527940072780821058842078079104601982536661541250256569171610259228086325940104696796470313849298019,4912451969686253803995791793254,8533844848983805534306933864,71879657775652450860890701566344466885321140129057243518701231722013711203375156480134448472504707060646910365209114811499,8691662554417304413943954566535936788676886904763240661102781236868610108390636797810856178454027005241271475677273201,1071090330341788470469047808252954967248931470446897151835690361627174875209882911112495875644988469720398033951862,1071090330323869965051427856248475375264595852687292325891046869707038215992118240063402755382862113801604574583931,8098353670656407460578925692,71879655312726707025409664745078328709541459772822025869565702975954675800104212870864732268282268812443379723833868131459,64987076826748068051752457444484,4391782442520873281484805473250570247301,2221506862813077259319000716537446445882503,1377629859613007761030332581270588246301839,36467540884518284819728462971776450137529489,41524357311828503497881665786438613883130658471508303560895097418179845269,69691375926674459633988532280474,70296009878328202699463053026765294160151819163542511367701180178631246090681932654351047305950538015421631367823380028573,71879659007115891579734930148449703654895723452060248046929324023598709423532755795367467049592369466347114305690989075615,8774372136760224270454495383621150360819483486366624916583987249694429312365550347647102255725749025859179935139208353,70971833087706938807600796861695567365816840193509274685263778768630790485086665964762346477745194261388068419355046681762,38268557045504173240084190248255092212899144991282766689071110703533877419326082255417380767790621476476577968735112050770526932671653,294816711862090774274803604225770937489079508141,70990108233261118352048372585925770115001607425864400053458708555794870800014130847930342406692615367098996608961284775087,35977523641029914675016332116496416403201201,1060869473037234961456517418169629868469771609940899662239014778063366625239330678264802984221684098777704302746802,2439314167963033696482015632252418683575476,36429267793178329651171461800500406,69691375927707477293315879181499,309096015041242321256354804743344842939671833294318218777916724224865780799321310365316042295813053388054277956672703,8609073220688910203893560485921865504603774144,8775371526176727516350958561636385708140764824815757167388488449325712057321975713326673887159873358230565128193023169,10750184345786581950621993501743243002634050754,8774372888293882115054998995032209157652999992868468901945273829289064638197315969986172255977128007018653911141686471,2432104332041428169,4762839094584240812177581866155680891520211523185576657418995791534127563358193544544616778791668679948646438776134118269931068618,24665990920427745792970289903944241071243271375,11280538137644085665926741493128881300747168591691749170384,2651903295718709625237453421678869463888085658722886386854821950268503192106147195786163371458972529537710348433464485453470772418753434066138,11419370053895838861995490939502920824040463582,71879655312726560228059225447237242033639453028724066396637332117105840138604524947684034808499254961257474842173301169378,93546855033423901963948141558262655476187488591084,2967430407258055697222784023499687776328941,9635038172238062894062288987299927787488156911,71879662700903629101798949002567377779854920942888991653229688907579337825418801352580796421689549119392731763281500413170,5517642507435715595256039849918410140764837399897612066037,1318096325729566054259238953730192214899395634819865807281036538,8774371986013142753701296998387510274167569225214298733699455858548361424943116278267724845288671657462014388891393327,1071090440465557953867325232941277018238199737131962959868938693589838991397601633298649238131973058898776702426418,45200257737617880965214095341021518749782151817177542351920436,2439314165528827616885910400875477365431606,2967432401262328468137103725624361966476599,8207183557138646914501287224,309095563882538087659629542680925031258277791955849985353953748972219754550776357802447433167219097963481107917806905,8579824580436797486476367880063542028403748524568450685521557000837048718002022737077001408599164203188561530406935866,3010979238090566973903397581733790868413755,2945645023641746788918429657106891371814204,3049090863185712081811295537766148908096829,8262797686615782008771681598,8774371986013142753701296998390494699386645298325425224378158887979466810777541259135787690384050950793707724388539711,302755782596620202663749624395686829951457271104,2480176575309873022230741349511995960438959743540545,36961719938346082205157234509979834155900226,24309168112203766376270893918418161478978870595,2480176575309873022311960132908206816200683979644228,294727699442745197566566350576340563532770811227,48970095653332684182216737507174433220174298247933018228453075399862622880733961569,44866601641539258293760081205140889,71887758581863890838351251060245055786421981993224861947648415524594895895552953305140556544769292133228756357838079630763,23238612482852622938003934053403299099729894829,21726817782901662284318319872750026288630601969085791481565651045897742345858166949990990638959374455162726080463867567962048943905060623948553727]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1275882882948318961279507905756698373294374724135360719214630608612851425669830291437200311837172586243341954824849522775704534646360648032820710762296180217212700965353366219491184431131169950552876837572468326477491940898886688220062496844222593036241944843989592537924308588855004621898444236429089635929104948339543509997184181869934981599172012161374465956735636689507404672106498093733916301034026458816507983516273811986455248267538137419222993814799079650043791567609661847976922956813689154566258943262281901755671742565555692341848360255050505049082249467021428014639273276112212948928583033607570073926026612605114100288063750872462574645262859826969038671549942840835124097397195113932928368896850241815849855988030720080535726368562385313789252587013182342838988016761787250280497629442176470203835685169533307077334861555259145003949927183257102537168047251865600171922548178311403226562840491773211206974832374897462570047459892545992503582212483344107397944439159909843556534833249214632215730712568806208902784326744783962338365393486672558122346548024127127333678778729532760913880490585748347688431371738466930968048638687555432644135931468093000129270958512577340658630849295365610662548105161485801572728291512277190709224516443999067869607293844225608027760548204031359527136885745606221694666526287015488557544870912541316093797924646466153549084765867601669092642013727994293710974626354204260013425837675346573971360614151873750155946467319036973771484317467601516089687357493851347986806779827869862849723440151545984792040817605135662763070947758254583099497458812536563551896699274480942006811650361695217043149040012276443632978201462316915601021721429000709933077331598902246972391102531804902613655749286306886255209027421387916996117224524028880877411283566416433357911601080173740291648606922747293190966445837587845886036103083971419138570113991033159692908855396334822830192209916924247745167083149404025046406935727421861326122986132841307849105773817865721810444648582634047288314442618949626122477596788830965470003483678711591690382311239086747531129655781106693302795121666135274383316614098079928784954695902785536472540572878953875501707290668155562428671248740946795045298663798282781160790160637798607630338994773142595189413326888744257409341957660934227580302575611716818777991381494457045014285817693242904178755903365020032594982844202847636603634039014467900255390092933332848651571078336470714930619052662805122385388066845385255259911552174098779141096296315015829555533309636419753229627808699161107975763168554516836978105417401061224487464220249636698858359058630856344953272253474666743185354660717652277201139475019965541678721450369818486345206903751400049104766173644500772563202853857782215460132706242927499933531856279826092739327917121589062210775145605378708608746553463912584558733668214891011262130860854279276801670941261185005234900529031056808685645464722877779654325187130329774477380887906120341109622959906728244144939567713083752032949238237119722424340577028428834859939542997232357388211670521813139785932147522669516951940464790440920459885168640721385849760288168721058982710800314173104557648960934598011103831477359881623481136077013463862384374600138)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [39516259762444720833250893908217018821505187751901962268765408262625090734578504835433633009260017046683919558993096530137978356473346,2967432401262328458466435182585465026747926,367550689291269701597495466811256315449,30506001939687760614737651921854141,3451289536471875285792967158278383979812665387727286564490105255632582,2836744687848180955778478220884900090126068,588838136294765899270725836888395646287714116345491744575262952893170413730675180336639545732785623159044270312751950393876320,323754814012373421943348305625581507088190056438447129444053624264413367273411679276926809232077393410985885697128147547455855827173351423]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 396972798068948366652306195153427100619399551127448897170110883027100015469002727877120242291836525987436852817559532334607573003336482341717906352467623681292005564178264927649391898388299228416601741613138395012242635986529124308627780623464825726997277701664828508779910016348452568989697415707425413686930412859830325437769601047775519181295396247233620882561594082488879294235491636599658878456495496754540970590421696173867665658913369465609076413018078587276834404174615571065471124937985450887854433573055647628447078544743409759953092248880203476169939257062832876951517545673696158706737169104119393019191030851198577677323600187675284840390508906587837098869473684880860087056613648716815783280234849553910126792249591409517033547603365256307129034238952618984417074756827383597482743871052323751737754470653448028397897342311448019378313284251478148886349714370220221138067008207821627568926408958034411412827470304016939204336566927092042731838613943797055202877667480928495000514273986313984388057216960694712917829678916729884904997330976196202978163134074721069008863544739814351970547708928282937755915224244405991170332155976420534518022519672429557702731551875031049870876626877139888833266654656764711331434632149687906213611366670313003507971096911941958226153279570742395399700155596512737937445932071479425884067592757057380774877529865713254061359047203652816847436316791658835190206079715910887933186710571215657628220240138702729063899347804274126329609073779277839677249803847485228322709825029220250868093092393970972769441545841440818352337157810790592303133877119534643717664326717310672436925714506696904245264813676259980561066864873999250499296490527078549055351819902529406558093374504323183374076731177597994631882610889356656954009224922839473435607905325300540836642067541509008754403530240055648707717588555336501778327032441055538101301595072678566767696664026560606749370230103204411724512674968943357441230490299261398378840700822371611129282497468056241610121112118605232401038897543902391760748061856648722449029552285872312024779119126580978977939120425778956329480770994427029095675386988282764424838552856658871309339760710827185492827002367087989013377936379197541172707030521913287631271195770870330584470988438135849027783024891434885813659154298627767293852812641924436774351114935249076320676463532508512385436945335001682213015912864522041308283827861378123873706990685621027219584687614833122841015823629162386401331627750442551288418700602947734876893192072637211904846195824710395661624589226789746606755270680161704744597388629763023959159385506489604183623621767660362599651351161820000817730285937210696645391314224911206518423267927994154890239335137696363753806184075739121997091728316400000045704738570497010003112365)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [71879655309419665438321025010790484165980727092955535226472528429342091519857810099687444547459180095942028092423652089859,297767842768954025997260547760104415236,32453598575241921600385743707185157,2415141491901328809888616736767708246830924091727882,3961619713264771834852264878091,40242836246231619887554211526123533,2221512846935236456656227658968276119855118,40891863462119040783928672781082655,297767842154857184562405401256725061664,199141017445507029897238936951423518152067944718429,71879655309419665438321025010790484165980727092955535226465944401998880674060394700807810635185844513405700896548072825168,588903610486566399777051379476531234227651059959037308485327229014752471422834178035035107559070220430685317709591296457417049,265865153628381021273888074220221735258,588838156498144877452416627231493872724550779937236938905200485329820645972169093879925803037648463474576469233699488358572380,329669314529127012267150834990901010781,21724292802911627330506937575540898069272032747600964281652797486172783001028120468246260826362301549953538926785207813828794421239568072557306213,588840859790989156162818445421685422573792499845498168871404234397282564901208333891955330967786612543991724488582494779711975,71879655311524106425679022834557827968083312470707716931596272343303707161180033926825355285445841074084473266220950462954,71879655309419665438321025010790484166830659561025308712922047159205782628872147983608828137074433711938725593507136905717,6566494992898245990818797672332080800688244512538633121746727682841679884411925061041460055697784148440008518465280331856486920575602268899222801179839852093266150400511]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 22985316431479595500977966759878176096056880000161226485566152700513181388850697710460702483304663819577637472655151887751676930866626723098267658486302712216407976038237023287030060908847365330853317520899978640632588967227694786701934018483339114120237772024284285288411942883679498597866457257854044900544733099720942033233228539844195721812001506093772479728617031539864551434091227502546113971535746013832324648684825600167065305226196338203486403558558744358847064832970612509109887860795715929216486088385929898031344560088642855307301136421096770584212316207910236348351549231823631624506518839218406212673780596016186319993945611512931402054191657710829402848431113328510083264771210282541340682837343961606033330933049747088035658575651742169410129054777254875198326017878273398479852167109953071619338559346518621189305734502358324760149849710685262675764008795070361310922166753953388858262814188445510737747654312252713895148298329691421639887833247340787518223238871595489666522175349196464799889674580829129289970562811058709085256840192890312953725569289401887385784210529473694430357873525238544210241749651677227644681141050937421463910640595147332293310342511646079648179598558878036518352071670762619765053869174636780983683831178507051893618119735542031670685520174155705100718304262652518789121332207493939911846235996388097176369824888529064660432288682484825283013072361623892253030633280466631053660249986717475024384196495154159023242124759653158721227537186151329105267536466976836025751611947595278551801257138088377832466495513220224270669924424174048677218084702478595677730303683381688361998404431445742420362224589587104553058205334633729794140751317560906215989202064661974122852805556598582995713016978212606848399597718157693703676012003939455694288510825867156885217496129650534505722123796543725869905895826671066387008655045098768041149742076361134664422622707340102459618417833029967830220223692319181031078030615041046352975516037232732924285538665138050378044474908158002272257403219628166681159210971031911666098132694659608687806349524102162685378623010256830713230071248819580814903427313897021650983119174635134004597030389711357073611150650010004960906549847657500039208658026245701566449223995407428741348004327465167865053745188620181940860659196692964349813825710124181143246913629751797124323583895197482041741585851500109066813865246093575122791316597428700412079329556680442544591381203909320976648239106106947648009249826576368791540521506682064756589601115292797455031821108463752258636509226018634641903321831518655409828870749785774952986822434417690263368325796448132881189322290663877989659278625081768736047609590353107118201298220934355773336261792783760954297346330896642097071180330638008721917349029680033215047086865279417859426261756630472403642663739777782106041339956700163623884)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [294727699442745440975288636500763532094230078049,8774371986013142753701296998387510274167569225214298733699455858548360328415442198080289121763630128732618067632300740,329669314529127012267150881179784618693,68470278517258043941040944229005258546394041135729421902950456868227657834166306534481928701109685185723349761353675023050,673534864514821385488085038173870739324997960052089548,8153971047084771899872649933,69610099752657686901765395577682873032698780225297724674543945822387480478047850105727818287908716532331503731758529094359,570245967464067641975665929737678286845731884810907142708064275034227694990864420418116704928366948364804779706123201351361248,32453915545923369748512685433430754,2414410741088109870142174249199597414487265439228646,8497326629963096545625658639853866336999362820470913656560540261521908871507853364661347972576617823798870007284343529,24309206231140994731761874490338382261711119083,2568159435720315112402477508092933434422865378474108580698077145700210899175540748274475144360565572005741111897867539926425741900403364176628,8497326630238316379544467221247164844435613253366501455260733996370419532234284109791966149545020050172085089670898422,45615393941379113081989432512632950897431632443073745878489076856297682640579828687973612603661496008217052301398355342369639,68944363455813062337321900326643691896944887741756401278255877320900970685632686409500825164584866941387254686751626732483,69610099755663821407715902109381408196589131620338598337146595257309660688190659188415516930366747557051177478922889700297,8416059992164680461098864785967247546013780241913623202912094399470166014128629799170414560640246871080447317068850170,362233777308130038105880238570134938620,11468907453925998928824374543858731042610839152910205820759151387647]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 372336971285337272918622395042951492597286477224470698529738241249274017411520838191013554642827411865203106658890278200837786812009225338425442137318404777516512364008582239766391927406434009354479136069678574357949044865653632353432758937845220583187081472576371726406394729420764416363289742455552906008981820536782185031725176862308132039715088809516943985582717987548006794203591132762829001915099363127397679901570171387213204361735450955841973159803270404854816214437775187914859130542962918435896043722533657467133969975609327945927653683553786801687412567193945686670373326778477880908435771896630930653506828750697306909549151838729091380238286446072853167236923278483259552511977395348772880390435846044490619891181747787897830737010787998118062311968779952988588591473784072974476534234385582111225419329931298228386835276594463667896180616244841504864636788779311156496847846317509755240112066986806355967043537866612021566360740707569343827353257899559212579341768111839563980462398238631231914998171547873553919981956467657120055769054498020979007863873440601270950968955560517561668623764570481005607467805168421335146564531744536069363448681029743050716587436537663237162403949563342213958670470445313711513518030325372804342122092336338553970182191030240381178512882345018296617477546758972935456173825719416784736140034361789887990243039774133357219217451570003500677509951590861009835103555928979281067195564512769928726936627968673721546614636454702218763515516117635753796262748961845415714415250576888781774812343130930486160682306513535833776597959744911548311202370800384263856475122444199434792941141172161160965222674465312863538119805234942034412199755004601032178469622439917837092814597374508202608175548686893969560458446769314169858806380988077002631878857594663930140105548058240895569696403040049621582509884913581571851997562992719450855273969287294164639010028305214500304524770287485260029676949962053899842797647389714155471953499448945618912437506636355531061517892949025742518606741449283941556449203266503590042720830610726144280701202286699020404915740257363578684144521194267310091544154563155428223307905187058358370824123833035237677579568520810541352190078994200866718004947371892587055931412575912225465042763118595482480261942946939817808400224366005318305602817110195993464999112859189872987575796057345850564497356944773195785201423159307640914288347408520323986324779517226782407671251256999012679830459566112630261905660505599845618994184797323641533620191057371870311191672830379362548665690565089566980154644679094120765610069651994129855126686282715187923752856090741448207087928009693701223390445945301100453572271483777467539695901668109085933201599747969386131674835634725223112712871001626341293528592484787550258952400918626374578275182531199294172649061136711555097297712)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [313496668127569828955059159882951107330674206809442801120830058677480750429495036021897360138375121656104155371536210355224509677651993601,28272963882778205114637059206242097507114417593229452390200580731978228744,766318296094605451030053127822903878407445277968180242,297767842154857184562405385863562273811,297767842154857184857697454617018770452,297767842154857184562405394659655296021,2967432401262328468134889683972356111705110,2439314162932590055935668003166453462213656,19784839103082949637531896650885766243830740787784688665,8774372437392076608854361590386926715685513116706573247916177248974447814619288168908770791020934274342876650573767707,93547479535968531620731754838656181510778814211105,362233777476504391001411351854187455522,11419370043260716583817042263760384773702296613,2439312173633945272344174482106995913532455,69691372300930018442830211556393,8747283107138433801686965242346883730323671326995379232127262227653991986964334256527037753373102709984215498580141098,2532120709827301112727488283377714480576591750710792484746261614076139622729307900566887788743370501681153157093046461483,2814966616771087183193542832953711172330540,1071090330323869965051427856248839684983721349893240383835224473626286699124807811562385027039570315005483829797933,8774372437373674865505148553474666749854622990453991176848930675707745014634083828583430584674273881209747968289252398,8589247504806682855256204335,8747283257500203065996053543552301626328491165618179921999772724419224417084980814151097644460674832656647513582969904,2542211320508136983410407677162556819955483899551461083978415529974097052606324875208729683120408720369185544039135552561,69691375925493147428529279968307,38313243082525698008399644209923057177961524,38313243082525767351176026633343068502336565,309093609858368445712433887344231775853441299669561421196280719134446134824498146754270702546654330725737541786510390,8774372888293882115054998995032209157652999992868468901945273829289064638197315969986172255977128007018653911141688375,2562386379444690082239590019252641976485815938478452169601022664220143689282477116830959206949182624776206674721866097720,2592645887537681565016972888981180096458880547305394756932594314239092579827299901687456252515761617339599102389763810361,8774372287066949567979821968547908555337053238410308046716458950441122836572706221248490202997537984584550974245413946,312791306084509859617571522115309296178609478034170244642091142993081377596114396302647735171962479266152317481755707,570911791224741243513593725497484349,313497649652642291431682796104027559171481977687030003165720513685063719517333790785735171541680791200138402628816444280344303530210862143,24309206231140994810961018652428933074285667392,309094812348911600032996618044149633451352958626307844013495209970934236181783641604394688143262224861835908582843459,14630377822938448789117819875259204533347263556,25077355765007836636427060800615071193452373083850635787752393394541603431841147239708348369698938356232056824622730304376067572778509383,24309206231140994810990037004170356694546490441,1116254448688469282808046657394657829332042,37212227577606943303195205076798220999435340,309096014802713980235609297458215189591910974975772885072665895346967578982400910017897577098061568826644368231343463,24442841900342191246553699988502865692618237337,40242836246230734317731287372572068,2532114553263832926090111364777698833136934707001531474525156059910942485692780349638437791239319353725441358439553017256,309096014802713982423026924752880468384940313886487168583666871690328226045615205589917975483944324177029361456752095,68470278519663245162905416070519197961683707251516200398139143263746297429170978609756600570701763427716335664086982436331,12163153803728685416714999603467223962716220375626524403181,69565944533257825374753697183137066415600325230612593042933505187673270693169699015330681976852536197718002537528927822120217139990528335415657006999039]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2890426191151575470564098981287898112025043856505276628716204237539370410511965602054740884413960922158938062432661151273402095562602242599890556614591000928736771413179531830163230487244356020500844547693118474481617546422118085499696315451426380360860771936799972747179851741106110967795740560535977909296799130530602007010202501610644514116174821942882624972119121114482199920147843747949133185171756027296691589520042600920608491060386129098392480767648245793779034422452028551663363554394375714317302292189801262827233356161970777323680995074883316372029738802070862643381823422722595954172034908952795757387108791413956410858709003474637666493435844196132200237292556524878296549359914537771511717352402532110278570324524173438726566547229630534167034624456945221374428672438613389623180916565542399746754398684029945503309573881124593074392810157977234079315559889997573873028248004111187782840382812022399198265191826029767091846981229756684833588920918568374411517774996683161936487645995448112204472843932537033040233640331757758749030099240673441590820835616953306190566480476933680547549803278680416739730772027739834325616609052883689231401309961328945200173679197174292310606358428283605450109344269879360468564936361016714248407498981030056409035165368662579259474791187246557270018874962129725029054746362168592450813865007710748062150099962396094963622109764963984199194644676746667970167787282023333977155871096771749183560233343721529694933265117770017933072309820182559404573918753493555090507320331239305296519914175905800740503270720450207349935054728668758262514167143789685975316552857974070240413941432488077726217408758277803605837697765282316187827152820037681715470067637423253137427240349696219786331808963496161160737651275022639043767724922430165532430553682883436950864886309053373808391321451649484971289855013312155197596548406513979421036739800197841641457616505291801390201993278178004807939704094542963708583525523768105352701032363142735822534814252521290619818462245315373827155862509539110748848285187303374067533748333556442928525048663050340357823108386319410666305841107907639804905814794864311422977443874574648114753657316936557677124921814373316801411619821155939164376614393529866519590340416085319911324057353930468154007531270513997390786611047735576874258166484514666710530239610553565358195027519146372574286384000923057874852276599323664272353080993660910457840442353731289305222563851463866403805643746680660831967675921154606094915138383274730701453035239833941547512797233676253507025869124352919261324616343470944624709965609091721993174274384004829768720386606917198715108184611080663781971713563514789855728490257268330730901881429806830027911226242067776527913563464369307813064238699070786922690593637513085072698750053859025973897277589062800219394527055393151502370879051960596571180272281878160695148699210102568880138077061124220137243346579190861860064965045823390872325395140997641510022210419900414496468834305758201233200355150046711325086843024)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [37731447119471921415479650568629783885731320187472276009846911053096449838783874158292514994961509380722136295149,3644650234838800511252675733232,36348613544293647046386061483714289,10873576073915669069419865026592044323333050623279256045211143481077,297766625527204496294479848002803476218,36429267828239540107684284104713979,297767761579826788330816606235070047996,8497326629963096545625658639853866336999362820470913656560540261521908871507853364661347972576617823798870007284344573,421299992244994196849624447757998090941634343052170109704630806277,46359132370387879768461162607403955450001213541735119846545737828794690215380564900455371367812187857257759037965794367612699,8774371986270019083649963077765526494677746779059216587318052936389220842009933105886056952220559316421744681742870349,71879655309419665438321025010790484165980727092955535226474173933458042028009013974173212814173914865801894066555052992382,39516391762514011316182890997891332736376450330195320366028941314478248455834368168837670872705272522924969265271197125581138313717654,588838136294765899270725836888395646294179804152754555675455560636317633129323705005105299177544608030862371198117699481872294,177985060968264635714067645782171236926038440140317915073332833424746606894311932864689920105799465431568834107969992763854729638642921161477840807935]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 306907555521204580798286651145629990118533784054391490909895250494118994692883427850357747330613055263987024725341364833356720394562595365691838871229058769539505300638885663993587811858632167430036373409494073602895093977745938075126272995018418407222438756383258760527143053834261241403896570936366012110570153277776233384027921322830363641173236192981745871248069577432016782130936666282954966525584284424177698481515690101919922710459677196500424297936621575523282279705052600763628251388724127124450372727360669096081970107478483510669335467399147004281557897874249294888774018557972162834135273688167539152710457414642939754103237625413473737250767535039152977789746458538704635212565411754138782681340159380760046230973506636062351842466908178567586417628609159581228350440207689009231683963005097610287428048209124615759764046754969965128912368313976918205897492710854901980308594258174487555220223056889489494428684398815514254138352493605627597330161536559503151797207577397208526266557133808311664400465406654830552915843880665559536152500255110990774393015895510009492887258496573902457373469709390615163970283404002264785315827477223940674466762084285704405441084871228363738783533890688348532992535953273525346033143518743220628914932814261924423496807055378531950150695043364340411085482900268168050503686761015921135446675987294798484536873151694777311424750985096861158165719769692173497578525717807601135471289425615113922978368320035103380650809306316652349719388927440285947500011034623192071150697070087297359028311576988591939835812613369112677555531879508890468737597161078672385344971252048611979693740888055988767396292503585970828848154009343458591766958646319866113304494596220227485567430103064669137880836474227304660546677192554775307417401639787179624145791914070778884472711854252998442396711097113537419589605075311928809070191166844245618748678250667407377144833604169190231862410190097349893354078629306547674339332075438010153023380397474155867969207243846793943716267006226611846673235924511181957168019075446791401166218877362836122936239890685582901255501506262001355190059664007102578547045000879246664034207082345684891889963785222454051167690487185859801739233887737489421950021687489097700679896418658866581514275328879841328816004350314504297090499198548790073307934283501973897279034942901436572501358574015046158287141041702898610037470448901363673433949885408089339753627198701184589877181987037506081154000336261904093752028250413534538249823095077330890078557848108248199353551421760857260297739810078022267439693149441810529742330106716024683178052858573611744519650217032030176758629875720889234749408971693597103890096265898680105867624305556047163206918987562654061798077375354233361713787174289057474767121689789237879047191629989207927847446013205229535008694)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [19982861622743777738224992282155772763061626928,1071090330323869965051427856248475375264595852687292325891046857732954141652275658945347790765447137762817465231475,46749997421234864375151999152838137404418152155439531083354827589465853258288040244220835629946420248408706099316,49455518476590320253680680800339453659954938451781915574409626788670958055220069171091016876085673794301495191669,50056745377780421560020387833117523938963113184302445461310693277383203565649408932617723819672174582277670545526,51259199180160624172699801898673664496979462649343505235112826254807694586508088455671137706845176158230021253239,51559812630755674825869655415062699636483550015603770178563359499163817341722758336434491178638426552218108930168,55467787488491333317077751128120156450036685776987214443420291675793413159513466786358086311950681674063248730233,56670241290871535929757165193676297008053035242028274217222424653217904180372146309411500199123683250015599437946,25077328036957631248367181531432588132735480235779171501750861721228619993241853528451316098141275584524259804271584259498656618889980033,2532094851959754307276258204842560562644995058248497408102150497871950134332154548880174194331766521104651768752991479942,109478809488669219427327286965893471781345343704714882217060490,9833251743373016965031367973716341791806109998480261654672,546034762315597302488589320693273721459819681065064681426045162404312555338950031000867504923561519785727717711717588510288059,69610103450203569577107657438681431499723130470081438318855502323514122923322969348483188827230271887388306707213271017660,38268557044264541959186552986165138938367914820790665040994629581578117092882521660222882985130472905190784795951184336384189056264381,8497326630091532468121102644504072307136279689155521295953964004451213846513521045722303121828538862773037045731403966,4393627411717180653938403872850583857345,1392033866180749601017172969862459705018830468257140660336114601126177665071324846432824620526192615633140301858629552104879511677123,70296009879530656501843255639444708225707959721558860832742239148890770212788882630739016477331784168526339258978150754511,1050918240397635589228058185174551841745127,70296009878328202699463053026765294160151819163542511367701179374892477806133557836010468534803130705850139075386298968297,575864912907257270516294498968252514631081674442317725646788241958482990161804109528900061528802471832347690425804483815647468,271182389694265044307278292403639560429,20742921027254307285207107214103704263401263791047970372275696927834759095760577878091851188974892341983301196796035313281310,1026900153086397519035459389339287209757495009847033379203818470812604096635719186473134830411839329846568576723248,2532094851959754307276258204842560562644995058248497408115317547437498336694255769691091934694766704900032862459860724041,1392033866180749601017172969862459705018830468257140689996078438526049395449470671305935588072965667393920771258138030711791048305097,309093609858368445712433887344231775853441299669561421195677602377502053134094556488250538087566501688970049084303854,39017177862255606142418370428775894514907024508261711275316701436476279631334163027488131910179555103657931118101610438700117333748223]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 37208748385554187798586452059632001493529298891824615518269672756268035758438383145265757457569656423693228201351919711290469179972079645402084748282509282251894913409757120890864951539206885176360854125332630894097942468825783852845604025080225130665435222779717524174406756758476881952915552436718745921377004988110429695451750187393855655725698892462101788588038700030840021514453624299537320636566798043563595434557674958232822937330504191956084188894652580685050810901873901307536212469587414480666449367520047107561161682434928278072638453893012286438446697344244539347220714230245467029147919057495045693612627003485036745971321253724492350796510165494414817578902759882999146790945936911420570922388597816374783173061099371631144100710587669535687740862825006352496463403543091996266547577217219090104045234867130014407662029758264478579034880643031570176806593667783972221216059853574990777126613025744488460496648422904942955609752714969947310257798416486814169715849542234727788897847040242561709722069316835126118869748373771133052858256244805960570708975586315216849593571287100992740637532605529566041476986342492075273104061924222609185589726515252509383309807911991642495944625249203625976046617119026272398470180066834930837902186447649306352262094845196372781410134389362638147394896651518904258042540579002321856800941988673017238345730921531479603326661724637533490651791287948886557230152325751978591532577473536414752040575817396290628798771993400629516950943845831544956522715183232045570501136418110060464482911066403395565651049286786905090883555356863977834869455195514867260994689821239327238150882957960662705881606050230369194707472554582477362537924412637583059672542825775848905969471356678907399719402683873636477586078421799842979268739412218290492498280618149493869533481901016214934617366529625387217107572716262268038132896580514815082244138320843152144530608733892817086785239905230283219582591176157886021359892129311345027446103977900916501766309041367893877906349325946143639376987437541745117744844499201908132080484885325358281569659887561493236413462696577217412553103564128194459420412248287940363466614710276679209631736306252667867052708516400574170874965700426911900049064634072680555436936080608494823780481040352641509001385778846900844836213388815480143545144581620300115110662514347548978367234550534091697424329182325529565898222546068883080659630550796204808300367122765699558762045466957657638444428694363584219623477112492882151776318270394032603809952330436206201562157734576740314755493316902354071129720988844891278003637627183830368816871047050213916847910776115835975610815898150261365564319554891457790856129501367069549577658842155898973413497766708469199517704148067800648244872543081368327311952301836052191126325575625957944560526016014103938159670186439579399174952718239363178242229065995189800632158191939658209029620573014529)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [202828481218787309429103963100727019786000468769234233406622108393057044279465003410501929686833146515947088105149889051342401454476705769992,8497326629963096545625658639853866336999362820470913656560540261521908871507853364661347972576617823798870007284345353,313532152754994091643778084969131029441513047021065878925177359112449129306543734265082645237713854861035873746039216730730457317125499410,1392033866180749601017172969862459705018830468257140697406772149741252431444359028597738238795769094964741100908458348397104317180436,169926009055267285280416622297663538210306453644670495288912615935210674954243695270584558809724648030825719921688661748015540757,1392033866180749601017172969862459705018830468257140697406772149714285902558013711861961690682244685994916869783423407218231345261078,169926009055267285280416622297663538210306453644670490765563341629189188400330907024591100783114060072258871738410306914729699863,169926009055267285280416622297663538210306453644670490765231855576963432392953623874022415466354471337733819654352879463251946008,169926009055267285280416622297663538210306453644670495288912723788161380015372525198887935010511983026634962441613264381110495769,169926009055267285280416622297663538210306453644670490765231855576963432392965597226230861269938905433429217956710301099981122074,70981920003397491595970609169508008254826787822779123328337883040471879737387106073062516024296820780001501039033411807774,8748303088631346775336932271606651428039258782008217870820428633870909339951425978583218487145721919754301761411721759,67572543208079392126668378579367663505351176963886080075055019979842637894353084003418441190176513808996117232944903465504,7989550346296547512709917218,536331906915403009957790623125842467,45036969968687645557906506617937369650364865923150440969605831962983392298438025208812377161011256463013141728429099651803684,5497676998130816108142884108634933316882028535682695794591002135996639017094578290193300031903976390096844531852181088805,69378100740022972744332965320465834902694224986529686412081842659141691080729753193285996377922407555900176866442544785958,5578372306821032001569631582760027437954831841708609029366960240888534255282604577525476449193980697329216505976329447975,169926009055267285280416622297663538210306453644670490765231949945010317082707311963737085622327865033150343201062674457841216040,45698025946097834968010429080305068483835346341948601233324963212166060514331707993482888512496715274214009832345116805802539,46276449918789302492093354974833743143685200439542347300199030908031165581663480421079929071631466148455652142867012244318765,45037000260215130236809624958863770429874614569046399146721021413885628762167939233484681923129294508169115486187026122910255,46276480201696846359844466161425216129552873349604426432879737905025139620736023006906911692703760667258349008733944919730737,536106215576453703873737663893842482,8304979715248758320638407365235766025793535524450583611030567192954848785276451079994958985041533559478643209703369267,25486174810573354623594241178508817660474997264780673732121916232376987370515784728995691873800172723901567428262063360185081268977904183,8664786058560128612771977227976416907511954221739058543701114586857402603852175962969782098905177508795743266832230969,25122755448425551178319579274564815393298176584437014701981171132786667726459085767332596348443290941121186167458930271218313968163596861,169926009055267285280416622297663538210306453644670495288912615923691138128173451438275346622937283692568526883040631866702015038,70981927391724830472157986117662185322558439162040212507853149292613682991270619979556260722081484168418597585896199006785,20742921027254307285207107214070256129187799517171690988163529331095620852466852545034842930552430258292524708417248990177859,169926009055267285280416622297663538210306453644670490765563139401612392855965198698047628375926847607309683184419098733469346372,2592645885283043944779975040131544459844988456455784016958917995486811851489077938527852249963680386816886388481620814405,2532094851959754307276258204842560562644995058248497408102150497921055845442540931584242886106215194968551228906630392391,35977477116832919538185124702273253060749896,4671454717448589931370315014735617279123401281815156293808648022404617352546707101035487242035166524762327616765664975885546138185,4565178071326978282870963248577174152334322060684607365350234704682596333508027330150819431161368625230720567651969561457938508363,313496024868202528288739127007073887088375253315560981431385469222455292996050981482903471296272181180167322909280086119793057871125654092,5568285393234755014891288148494390174586757815032249394096612933987074422172783149270267541040488319419914016383039547982,169926009055267285280416622297663538210306453644670490763685864395285359677425438835841083278171494154251369554337929179007396431,5659073775682114229548481763599113168597979950710739863682260311325660683281974664669851120805157004267211024234010749522,3061197270136429595747946964286204605980049732146689760200645307089272368804925239679701865322077665811489569645330636148274112866899,766338759124845633923647916447624402382787955503671899,3022379893757611608062865014313306130818951407070618954906398038788132375940538113254438775612095290057763979807013045687378975500892,169927165994024446055473736554087041162486924488241700318402255015792189059787296332850861651470064194399519767968935782767503987,570245937189778836116547377752366468150747287481978535331201622660711299573811474097072079957912887472590484615911583074331253,69610107143991160283903279057535585264320782959599687516661861509451463942074173094909261628151410945468274025785676900986,20458398077111342829034119327839690879518861983761246843,11374746790744855695925544814068252799131462268,3515197122908909846404891979229726114991244438790399933913678765356580059138621092382191768997421656923160923206508910849378133984573472171942110470779885955722,313497377931013341948997558084577220880237862107786552719301241262694292807057029113567659366512237414776155864149023773744148776740825758,570245937199631442106633355553259983293389756750587626631101491411928041275932455236790440198394821874650545782401220435094175,2432104332041431797,8498282130237816659468932177392099929925860559271139866690261508206811154132497002077635496271596083948424270291512069,20742921027254307285207107214070256129187799517171690988163501355509424796784552260771232286227797934985887195830406386658065,69610107143990903407573330391456207248100272782045842598808242912373623087772362008739803509757375972316304864288589327126,2532094851959754307276258204850717659339989537394314482040989364128871681889730759514145012648307963930351308935985736491,69610099754461367605335699496701994131032991062322249006911852444501615553221701686548513175984804089060265888599632882530,3022497001971136622354496835829870608715662722838007624965108410208533729635450689155183586196602524453018095653812235443228536580963,69610099754461367605335699496701994131032991062322248872105535483090676948106230108664855254934930294710815801025342057348,8497326629944744071739959997683375489600602308468838561815444420555753408078198547200960249946606108238466507142704007,2444738078742916345895621290705555471313805,570245937188547523422910050276982748147617860288615450377785989713956675802118732277363628580070215165364276848921049800223723,20027463153023115217341243148406747846294744046,1439850472103090925416120781322398608044527905304494503867584239598571272450580843574490856430438375553669139404837768423149284372298865628232795916708850,11567244030240796571050410059638418521815129997600364408911659745248533735012399269482799061098141407699814931781933339526567731189339917619210394599990340607]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 16492930584290038044582784244837719943168757450353728450488190089951229338957403998063191234904955054655567290818688682089631618481570770914764769737585713271203519247079345387639113404793311395331100890818018025987551022927546308567253500608103807497999612228152773345575422829732848574646728080996240789649758493905885468259019853494149098456088369842750579561602140213569837395631959186706529343873915478817188658216999044114378334447677424201908005909824224734821236264301687617183097523365833348573456815862023334952836264597093482811278833841283641616442280655631763343867280378896842881008785977735074591292910865798268625071828773525418379207401284257946284304643919606504757028428122984267216158837578256348563650543840183366426118225767180355388347480799644293740021261928047189851695449442799732089770692772091810155206666242335593442754871745059800561944612279092675735729513256807045447750462181743145820386110158862339752969495705526993116374882597490578626465520218424015357342770738036247320246954476304901647668777124326749073131816178175982635436165914584617606132403548097469250079548214524418102572483295140194693989813312934975152282168004580799550895970178295223061219798869065674933319372935059718243878656597637660907899560997018597399843655903160310451881789047275086372779750446989801062421324887467187839158954359423171654101365099656392549358812760501859522700042449459023425916391210754311176818595753009540808239375264994628802680382311594018112097468731822224533667888778141005072909209377054073791596091832910710687335498715538057091722892660164916401169658743432608157151743502028193065195673197241660757947588335668817791664673286718435731180165713107985008516582527994531348065942687406882369378374544197257899715521934716885230757286557926675930581801156628091964677184441889146483101111617242500589410182926680327277192222820817852010429927391441173847851361630944027727895252753204221566443123302771142650045347118575937673770997947884571038790264286199969380530981861218903366746505626986725532936013222975578300822012549996696217389354849228564043530585989209304323575952170198004915760759302976195111964440318005657271583031352475326868195909815308816785499049636836502509762260314174414796524851858924013128267065923613322282024624005475912375122877433259435875886933930170023457611188819564151384170338768423845987806222388201378982924424619360458488351860614425743819801076379929524545364702343464180718911525578781777495156398871724179938408445781962427575295285471948904648426360556537349337084921801853337617720369954622809020044334563840319124604518312774729293505176103192097999942567150146114472470490840842582935082912296183252244204959713377645805853215861833565806020550613971926572808515648742908169318809082038504762996528919694705692616393998215783230264453672846563590023985595943988450185245335647940972283336549519711796348210929565321012165117080297458160544294741518788130736846286739459012179724903456524055985209571316291439627155683760189882847733587741167546442861288660338622927409411555956383909625757455651023362156174022643184615732164232356050672664798012322089440)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8497326629944744071739959997683375489600602308468838561815444420549757597209602435968782542345883389453579072839986670,5977791455927009186895255194662544961074316678037044252287490492353425271008765,36643772603509744451473602274257292162161278169330353708105675434875435936934243835218198062462201505941890492595206000713326215147007]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 879768507406481988444182811466384669983912961759640996036481806759773413972122927385870341627074726120352466790337404266273097142685285451353381070463645871785656715403827675263763316418745201092027619112303778764077654324697870935015244394696868397387293016388017186138611027345702576901366316467981806666309444355371165132455925171022941100417346141849663479433368536363920056139799132000405442417924937795261354401226898636237403590842768804267508301309265258970612812114810862814213468339412768941942319263731081107698440487560009626544796514628870412777119251862912269846005465138605748242299673055835039860168635996032522540094681999189734775835364124189799897978240184426271772704796222948901710817283576616220533089737049771540338900393048078813043467943125511923550534864085286123595063254846241036963018076150424262411463194332236973994470881072602751551729481391841962131126039394285794215476257224993968860718884336351993644567626226355277751463921171649843174041318841818177621660094414995125553811507277806830387171293800545222154933258252326425558038073636146266682890178218160932651566563332749081390920275038133384375226864074096292080483126796823292312584660133158245025835241261540260257379266728862687948574483362947029439303849603167832989887832021355134585212828823363491629527783942128761147201265305675539442031499246324050685078062168016158109154387599145047325434461941308890625327657790481879787139296298625224537541333296267610125576535394277014065559445706128883805794386480774885989578802695145350345208073790063567620566873112931614152295220122523907466584230122810036733824160041224329966693032068973533589841042298462332452333370628798635309724177622327004940086418049335579369324380106567897303071889502608746071373772489951692356842274633179367083053431525994254806465614655586261628537117395957117347049002565689650569820641550186625251128728537381897424720967673289965642167309030473842579829346570988918283069848362732254750779346670984868836045888593657251077713852308644527745972328216129605276170108836420020462376542873413030072088787449396505666320761446214127919973443396980515400583641675243889669458832260980831483660719235153614487833878032824645308599615926290063477279064209333603088903130553362023996057592384957765540035119963954340537541442535922486708738574700906744758144459934347655268522455618211300431053264993689958161697519718311712424311101958726544916051327232979362858853009992286832669229608347082483276352000440476689425288964917365435567440254699029257373142939225916816942799380850051697317083345564393589821343757826724976725780344213183760148171654859087044174811333215314426807858609346364488039451502774700964176103833741327146534831927665857467120674547493737426812295311517546240335738808509280821652868304206781106460)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [37731153547164116908256086779274948874786422524578830720271090391161425157110050974685315858300790874705305382755]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 356 s15 11776 (Replay.Compact.unpack 356 11776 17164337949874674772901942517161860016077515041307222752157382626714520512819641683025005631555654765428367459914235016229552729242001152931335835952722280357494931980305374537435763742295462562510772038420506724394912243563575173366869281942824970857908590985224588702410603496391030570694730168247418317527460651772678562590357989357823088724907898517971030312929643639998470151387282692246831696680522450964257980631599788593889369281447364544211941034213597747402958510989141986026463595096294982414591835488879927217298216579892976435570208239640652972371078630962592465668662550608260458318296405767909676170463958183512647765624256568259642419802296291059212913695733607014018158952135463301378241115929054966880240125104045539303586385536448689832429469736055410889641452341996977679210258974323667074392918528219529124798927310400667668235335470782368949587506268868451104827821699225748854396430569214918103288416816825921922969417831624372454247408982507503445488179763332504879459272581423554061053627611118720276803120569750456218478055391899034616202940094855450091411695377412206219156103371286007252371864027318258183024884961984520675480647329486473748448509221681765361277799706234041848953378797478814002075722821631318012966328406109874715265882802903597736797607066257697015225318101323295065201001499476970846262733141062812744677976443342489688530144788579155558008509269593919375927061384163343429431960730830996314652777974358966529084160400311653953915336079410486845101627284667138339770001010437130538191299834775663109056410359418822708536270058181699287076742937172406016270278641190008747929155062645637502428946554482775353184300119982055183625021176889106694203062079808718395830807381837705528551216163564924930656860668654206530043930227123825675934419032033190479227201445720505352153467258443945325483966938406019436813918396056041163143996343058001144327769699736412460612323440224506924205358686193012332284889541834862741490218251186285438756591799921267499924462020968105199124195099481218083658002861980988885706576851651508)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265650820005732209404426352483110734318216197756760952111290647112 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12131
  rw [show get s16 12131 = 3618503058265650820005732209404426352483110734318216197756760952111290647112 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265650820005732209404426352483110734318216197756760952111290647112)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = false)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b36 : f 36 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b73 : f 73 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b96 : f 96 = true)
    (b100 : f 100 = false)
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265650820005732209404426352483110734318216197756760952111290647112 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265650820005732209404426352483110734318216197756760952111290647112 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=56 ∨ z.val=58 ∨ z.val=64 ∨ z.val=73 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=146 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=193 ∨ z.val=200 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b26,b28,b29,b32,b36,b49,b51,b61,b65,b67,b73,b76,b77,b86,b90,b96,b100,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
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
  have b28 : plus l z d 28 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b36 : plus l z d 36 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
  have b73 : plus l z d 73 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
  have b96 : plus l z d 96 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b26 b28 b29 b32 b36 b49 b51 b61 b65 b67 b73 b76 b77 b86 b90 b96 b100 b102 b112 b113 b125
