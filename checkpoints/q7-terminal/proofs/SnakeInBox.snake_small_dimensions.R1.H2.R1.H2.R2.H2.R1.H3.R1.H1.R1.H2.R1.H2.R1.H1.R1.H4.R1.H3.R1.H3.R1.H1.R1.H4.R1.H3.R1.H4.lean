import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 138003676356763)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 131404458746023) (leaf 4407807))) (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 44562194537))) (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 57842559)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 4506053) (leaf 62129454243881))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 4522399) (leaf 16404059292234702979))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 86322065858587) (leaf 140200551768223))) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 54516201) (leaf 138005018271867)))) (.fork (.fork (leaf 130303738617901) (.fork (leaf 121510599237829) (leaf 1198399711211152762293703704676))) (.fork (leaf 52232641437727) (.fork (leaf 41206341687) (leaf 434381398715))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421576536091) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (leaf 689) (.fork (leaf 113811198713999) (leaf 124806583574659)))) (.fork (.fork (leaf 475457037097) (.fork (leaf 4588029) (leaf 54225993848))) (.fork (.fork (leaf 55794309) (leaf 43433863667727)) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 29 59 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440421933773) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 38118957065) (leaf 4473219)))) (.fork (.fork (leaf 34636831121435) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))))) :=
  ⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54860307) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936))) (.fork (leaf 139105066770555) (.fork (leaf 124807926014083) (leaf 85222285795459)))) (.fork (.fork (leaf 452503003883) (.fork (leaf 99516876496949) (leaf 601))) (.fork (.fork (leaf 123709890928797) (leaf 52828443)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))))) :=
  ⟨⟨⟨(monoC true 12 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(monoC true 1 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258280467) (.fork (leaf 460020114175) (leaf 673))) (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 140204444672183)))) (.fork (.fork (leaf 89618989211651) (.fork (leaf 4506029) (leaf 96211495673899))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 42817151055) (leaf 35737953542185))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (leaf 99509627953203) (.fork (leaf 136903762026649) (leaf 107213323526147)))) (.fork (.fork (leaf 102815008776219) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 136905775456473)) (.fork (leaf 72020360486915) (leaf 51809779796))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 42145980485))) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 57285435) (leaf 141304224686273)))) (.fork (.fork (leaf 4456857) (.fork (leaf 56367819) (leaf 106115691307167))) (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 4587983))))) :=
  ⟨⟨⟨(monoC true 15 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 48934106603593) (leaf 96214717030447))) (.fork (leaf 70927023808577) (.fork (leaf 15976165094388424707) (leaf 106115288719541)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 67624059232283) (leaf 4407775))) (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 139104664330421) (leaf 4571523))))) :=
  ⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (leaf 137996964618299) (.fork (leaf 4424185) (leaf 4571561)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 95111044505613) (leaf 1153833264669805403740172337234))) (.fork (leaf 4571585) (.fork (leaf 49796268086) (leaf 4506083))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (leaf 40132468775) (.fork (leaf 1020129090227928585098253926428) (leaf 70926889525313)))) (.fork (.fork (leaf 85216110829595) (.fork (leaf 15940131898786537499) (leaf 136905372803241))) (.fork (.fork (leaf 136901614280873) (leaf 44964896879)) (.fork (leaf 44535523156041) (leaf 4440533))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587973) (.fork (leaf 66527500754985) (leaf 55614063))) (.fork (leaf 140202833862871) (.fork (leaf 53565813) (leaf 57465681)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (leaf 16480603444543774819) (.fork (leaf 120407060602907) (leaf 56548065))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(monoC true 26 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 54663675) (leaf 123709085573265))) (.fork (leaf 72022507954179) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))) (.fork (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 51407077454) (leaf 47834058006599))) (.fork (.fork (leaf 623) (leaf 92918464454791)) (.fork (leaf 53205321) (leaf 141304224751841))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227457) (.fork (leaf 16516610251866202171) (leaf 1010214688548219814063071363096))) (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806)))) (.fork (.fork (leaf 70927023349823) (.fork (leaf 444985893593) (leaf 100617059377319))) (.fork (.fork (leaf 58203051) (leaf 4473239)) (.fork (leaf 136905641205941) (leaf 57662313))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 20 41 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (leaf 99515801968661) (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 4522451))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100))) (.fork (leaf 139103322218653) (.fork (leaf 53008689) (leaf 57105189)))) (.fork (.fork (leaf 131403384741935) (.fork (leaf 141304358969569) (leaf 35737416622125))) (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))) :=
  ⟨⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),⟨(monoC true 2 1 (by decide)),(monoC true 24 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (leaf 443643552467) (.fork (leaf 124805644050563) (leaf 58022805)))) (.fork (.fork (leaf 53823291506) (.fork (leaf 4588017) (leaf 57613155))) (.fork (.fork (leaf 136904298930329) (leaf 4432411)) (.fork (leaf 16228415060087103611) (leaf 120406926319643))))) :=
  ⟨⟨⟨(monoC true 19 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 114908697059465))) (.fork (leaf 137997098901619) (.fork (leaf 4588027) (leaf 70927023825015)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 118208171548823) (leaf 437334549187))) (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711))))) :=
  ⟨⟨⟨(incC true 22 44 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506031) (.fork (leaf 123709622509721) (leaf 76425118900227))) (.fork (leaf 18143888236565) (.fork (leaf 128107132035209) (leaf 16516663028424859803)))) (.fork (.fork (leaf 4538777) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 58399683) (leaf 96218744217647)) (.fork (leaf 85214097530891) (leaf 132506789388457))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 458543538941) (.fork (leaf 136901614297269) (leaf 655))) (.fork (leaf 67623924883483) (.fork (leaf 53959077) (leaf 473577759523)))) (.fork (.fork (leaf 583) (.fork (leaf 101716972740661) (leaf 83022322917507))) (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 48856629288))))) :=
  ⟨⟨⟨(incC true 18 37 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),⟨(monoC true 7 4 (by decide)),(incC true 28 56 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133605897822307) (.fork (leaf 55073325) (leaf 4497955))) (.fork (leaf 4424105) (.fork (leaf 58384761) (leaf 4555177)))) (.fork (.fork (leaf 140204713140347) (.fork (leaf 4555201) (leaf 4506001))) (.fork (.fork (leaf 57729259741193) (leaf 101716973494325)) (.fork (leaf 138003407855771) (leaf 105015105871919))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 85214231748619) (leaf 16079778123998781467))) (.fork (leaf 458812007165) (.fork (leaf 101716973658265) (leaf 665)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424149) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 455456154355))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨(incC true 18 37 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 635) (.fork (leaf 35737953558581) (leaf 68727329169461))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 80823433846787)))) (.fork (.fork (leaf 16516663028425121947) (.fork (leaf 86322065793051) (leaf 56531679))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 4424161)) (.fork (leaf 54532587) (leaf 138004481663099))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 55401045) (leaf 615))) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 822053845287203943693542785036) (leaf 141304358772929)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),⟨(monoC true 15 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759))) (.fork (leaf 99517413531813) (.fork (leaf 58186665) (leaf 141304358985975)))) (.fork (.fork (leaf 54494462076) (.fork (leaf 645) (leaf 29140078370853))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))) (.fork (leaf 132507192058031) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)))) (.fork (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 137997233119347))) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889607285) (.fork (leaf 124808194449539) (leaf 98416693764227))) (.fork (leaf 55253571) (.fork (leaf 4522397) (leaf 57088803)))) (.fork (.fork (leaf 105015105675311) (.fork (leaf 4588031) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 87420906365063))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 14 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))) (.fork (leaf 107211175518211) (.fork (leaf 4440573) (leaf 4587989)))) (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 140202833862815))) (.fork (leaf 4530727) (.fork (leaf 40134925950983) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(incC true 8 16 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16480616639220310139) (.fork (leaf 4440557) (leaf 120407194820635))) (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 4588001)))) (.fork (.fork (leaf 58384685) (.fork (leaf 72022507970563) (leaf 4522491))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 4358525)) (.fork (leaf 51944013910) (leaf 87421443301511))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 21 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 141304224555201))) (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241)))) (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817)) (.fork (leaf 58383297) (leaf 85214231765019))))) :=
  ⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15971660945005240323) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 67624193450011)))) (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 4596271))) (.fork (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)) (.fork (leaf 129207851311203) (leaf 55056939))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (leaf 139105067163771) (.fork (leaf 4596271) (leaf 61029942616163)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (leaf 103915996749877) (.fork (leaf 599) (leaf 96218475782191))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258313243) (.fork (leaf 15935627749403353115) (leaf 56138415))) (.fork (leaf 136901614280857) (.fork (leaf 671) (leaf 54122937)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 74225826193411) (leaf 4440493))) (.fork (.fork (leaf 139105067180253) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 5218380))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (leaf 67626341195803) (.fork (leaf 89620063739907) (leaf 16476099295160590435)))) (.fork (.fork (leaf 87421577486363) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))))) :=
  ⟨⟨⟨(monoC true 5 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 58384669) (leaf 72018749874179))) (.fork (leaf 4407803) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 122606218076311) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512106102483017787) (.fork (leaf 56351433) (leaf 54335955))) (.fork (leaf 4506063) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 96218744414255) (.fork (leaf 4522391) (leaf 55827081))) (.fork (leaf 43488321625) (.fork (leaf 827006209390692394298373619726) (leaf 136905641074869))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(monoC true 9 5 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 68725718491165) (leaf 38655893521))) (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 4489627)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 48185458718) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 55024167) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (leaf 140204578398331))))) :=
  ⟨⟨⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (leaf 467805692693) (.fork (leaf 141304358969537) (leaf 950815326183454877938036244544)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 681) (leaf 123709890961617)) (.fork (leaf 96217938927759) (leaf 124805778268291))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475322802985) (.fork (leaf 4235779) (leaf 55777923))) (.fork (leaf 43085619283) (.fork (leaf 53746059) (leaf 138005152948451)))) (.fork (.fork (leaf 4440451) (.fork (leaf 16223910910703919227) (leaf 102814740209691))) (.fork (.fork (leaf 56711925) (leaf 133606032564323)) (.fork (leaf 137997098901611) (leaf 58384695))))) :=
  ⟨⟨⟨(incC true 29 59 10 (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 66528037642343) (leaf 4522461))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 4456863) (leaf 141303956119745)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 80823165411331) (leaf 18143888236557))) (.fork (leaf 16512158879041675419) (.fork (leaf 4571545) (leaf 56498907))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 124802288148579) (leaf 133))) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 54483429) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 478410187567) (.fork (leaf 131403384971311) (leaf 135804653068439))) (.fork (.fork (leaf 85216110813211) (leaf 16084264681195659291)) (.fork (leaf 55990941) (leaf 106115288703145))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44025258081) (.fork (leaf 35738221977645) (leaf 442032743119))) (.fork (leaf 57826173) (.fork (leaf 134702322065461) (leaf 91818415939715)))) (.fork (.fork (leaf 4456897) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))))) :=
  ⟨⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨(monoC true 28 9 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 13 26 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 4571551))) (.fork (leaf 470624609051) (.fork (leaf 136904298930389) (leaf 89619526868995)))) (.fork (.fork (leaf 16512158879041937563) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))) (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 4456929) (leaf 72020360470531))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (leaf 55417431) (.fork (leaf 4555189) (leaf 41743278143)))) (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 1178595087880760525202285363292) (leaf 84122371432583))) (.fork (leaf 53188935) (.fork (leaf 87421577519247) (leaf 57252663))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 3 1 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224751857) (.fork (leaf 120406925860891) (leaf 119311039013061))) (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)))) (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66527500509225) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (leaf 4473271) (.fork (leaf 440556167885) (leaf 29140078338053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 4440499))) (.fork (.fork (leaf 51132995575837) (leaf 99513654517813)) (.fork (leaf 4505987) (leaf 4407707))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (leaf 137997233119339) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 50467438656))) (.fork (.fork (leaf 128108474425541) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4972590) (.fork (leaf 467671458581) (leaf 131404458745903))) (.fork (leaf 141304358969585) (.fork (leaf 136905775325399) (leaf 16404006515675783203)))) (.fork (.fork (leaf 460154348287) (.fork (leaf 679) (leaf 96216999387271))) (.fork (leaf 54155709) (.fork (leaf 4571565) (leaf 4465183))))) :=
  ⟨⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 8 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 66524816023605))) (.fork (leaf 4555249) (.fork (leaf 4407683) (leaf 4342045)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 137997233135739) (leaf 4555259))))) :=
  ⟨⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 135805324288227))) (.fork (leaf 100615985504407) (.fork (leaf 4440541) (leaf 92919001391241)))) (.fork (.fork (leaf 53385567) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766))) (.fork (leaf 141303956250849) (.fork (leaf 16223858129850556443) (leaf 138004750229731))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 4 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 70927023743041)))) (.fork (.fork (leaf 85214097530899) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 67623924949019)) (.fork (leaf 441898509007) (leaf 57809787))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 3 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 39058595863) (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403))) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 451026428647) (.fork (leaf 137996964552763) (leaf 4473337))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 58384753) (leaf 139105067032699))))) :=
  ⟨⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 40266702889)))) (.fork (.fork (leaf 4374837) (.fork (leaf 139103322218709) (leaf 52642485))) (.fork (.fork (leaf 4440477) (leaf 57072417)) (.fork (leaf 131403384938543) (leaf 85216110796819))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),⟨(monoC true 14 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 35738356146207))) (.fork (leaf 443375084243) (.fork (leaf 140204444672215) (leaf 57990033)))) (.fork (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4522453) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 5218508)) (.fork (leaf 66524279136309) (leaf 4489713))))) :=
  ⟨⟨⟨(monoC true 19 6 (by decide)),⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374835) (.fork (leaf 107212249784323) (leaf 4243741))) (.fork (leaf 4211019) (.fork (leaf 1218209169838954549289179250796) (leaf 87421577420827)))) (.fork (.fork (leaf 127008827564131) (.fork (leaf 4538849) (leaf 72019286745091))) (.fork (.fork (leaf 4440571) (leaf 43435608825863)) (.fork (leaf 454113813233) (leaf 42334217674757))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 625) (.fork (leaf 92919001325703) (leaf 822053844696854088489839919116))) (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 4424089)))) (.fork (.fork (leaf 461630923525) (.fork (leaf 445120127705) (leaf 127005338443943))) (.fork (leaf 58219437) (.fork (leaf 140204578889967) (leaf 649))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 20 41 7 (by decide +kernel)),⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 139104664461493) (leaf 577))) (.fork (leaf 99509359386645) (.fork (leaf 141303956119769) (leaf 4563499)))) (.fork (.fork (leaf 70926084202601) (.fork (leaf 4522395) (leaf 56875785))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (leaf 72018481422339) (.fork (leaf 138005018534011) (leaf 68727732084829)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 117110136348821) (leaf 4440501))) (.fork (leaf 141304358904033) (.fork (leaf 62125695688749) (leaf 86322064891931))))) :=
  ⟨⟨⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 106115557138605) (leaf 4366867))) (.fork (leaf 46173003905) (.fork (leaf 443777786579) (leaf 123710025113807)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4555261))) (.fork (.fork (leaf 66528037642313) (leaf 119311441272983)) (.fork (leaf 43433863536647) (leaf 643))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),⟨(incC true 8 16 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 54429248413699) (leaf 138005287166179))) (.fork (leaf 57629541) (.fork (leaf 4465183) (leaf 120406926254107)))) (.fork (.fork (leaf 464584073995) (.fork (leaf 47380054034) (leaf 4374849))) (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 132506252353737))))) :=
  ⟨⟨⟨(monoC true 6 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 8 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876))) (.fork (leaf 62129454243913) (.fork (leaf 437468783299) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 4489631) (.fork (leaf 57432909) (leaf 4571567))) (.fork (.fork (leaf 141303419248833) (leaf 99517815234611)) (.fork (leaf 89619258433539) (leaf 51129505521691))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 1105924)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 7129))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 85218258296859)) (.fork (leaf 16079760531812474907) (leaf 136904835899561))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 6 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(limitC h true)⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 458677773053) (.fork (leaf 106115288703129) (leaf 657))) (.fork (leaf 33538661785629) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨(incC true 18 37 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 138003676356763)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 131404458746023) (leaf 4407807))) (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))))) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 44562194537))) (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 57842559)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 4506053) (leaf 62129454243881))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 4522399) (leaf 16404059292234702979)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 86322065858587) (leaf 140200551768223))) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 54516201) (leaf 138005018271867)))) (.fork (.fork (leaf 130303738617901) (.fork (leaf 121510599237829) (leaf 1198399711211152762293703704676))) (.fork (leaf 52232641437727) (.fork (leaf 41206341687) (leaf 434381398715))))) (.fork (.fork (.fork (leaf 87421576536091) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (leaf 689) (.fork (leaf 113811198713999) (leaf 124806583574659)))) (.fork (.fork (leaf 475457037097) (.fork (leaf 4588029) (leaf 54225993848))) (.fork (.fork (leaf 55794309) (leaf 43433863667727)) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630))))))) (.fork (.fork (.fork (.fork (.fork (leaf 440421933773) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 38118957065) (leaf 4473219)))) (.fork (.fork (leaf 34636831121435) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))))) (.fork (.fork (.fork (leaf 54860307) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936))) (.fork (leaf 139105066770555) (.fork (leaf 124807926014083) (leaf 85222285795459)))) (.fork (.fork (leaf 452503003883) (.fork (leaf 99516876496949) (leaf 601))) (.fork (.fork (leaf 123709890928797) (leaf 52828443)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)))))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (.fork (leaf 460020114175) (leaf 673))) (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 140204444672183)))) (.fork (.fork (leaf 89618989211651) (.fork (leaf 4506029) (leaf 96211495673899))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 42817151055) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (leaf 99509627953203) (.fork (leaf 136903762026649) (leaf 107213323526147)))) (.fork (.fork (leaf 102815008776219) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 136905775456473)) (.fork (leaf 72020360486915) (leaf 51809779796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 42145980485))) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 57285435) (leaf 141304224686273)))) (.fork (.fork (leaf 4456857) (.fork (leaf 56367819) (leaf 106115691307167))) (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 4587983))))) (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 48934106603593) (leaf 96214717030447))) (.fork (leaf 70927023808577) (.fork (leaf 15976165094388424707) (leaf 106115288719541)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 67624059232283) (leaf 4407775))) (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 139104664330421) (leaf 4571523)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (leaf 137996964618299) (.fork (leaf 4424185) (leaf 4571561)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 95111044505613) (leaf 1153833264669805403740172337234))) (.fork (leaf 4571585) (.fork (leaf 49796268086) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (leaf 40132468775) (.fork (leaf 1020129090227928585098253926428) (leaf 70926889525313)))) (.fork (.fork (leaf 85216110829595) (.fork (leaf 15940131898786537499) (leaf 136905372803241))) (.fork (.fork (leaf 136901614280873) (leaf 44964896879)) (.fork (leaf 44535523156041) (leaf 4440533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587973) (.fork (leaf 66527500754985) (leaf 55614063))) (.fork (leaf 140202833862871) (.fork (leaf 53565813) (leaf 57465681)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (leaf 16480603444543774819) (.fork (leaf 120407060602907) (leaf 56548065))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 54663675) (leaf 123709085573265))) (.fork (leaf 72022507954179) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))) (.fork (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 51407077454) (leaf 47834058006599))) (.fork (.fork (leaf 623) (leaf 92918464454791)) (.fork (leaf 53205321) (leaf 141304224751841)))))) (.fork (.fork (.fork (.fork (leaf 4227457) (.fork (leaf 16516610251866202171) (leaf 1010214688548219814063071363096))) (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806)))) (.fork (.fork (leaf 70927023349823) (.fork (leaf 444985893593) (leaf 100617059377319))) (.fork (.fork (leaf 58203051) (leaf 4473239)) (.fork (leaf 136905641205941) (leaf 57662313))))) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (leaf 99515801968661) (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 4522451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100))) (.fork (leaf 139103322218653) (.fork (leaf 53008689) (leaf 57105189)))) (.fork (.fork (leaf 131403384741935) (.fork (leaf 141304358969569) (leaf 35737416622125))) (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))) (.fork (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (leaf 443643552467) (.fork (leaf 124805644050563) (leaf 58022805)))) (.fork (.fork (leaf 53823291506) (.fork (leaf 4588017) (leaf 57613155))) (.fork (.fork (leaf 136904298930329) (leaf 4432411)) (.fork (leaf 16228415060087103611) (leaf 120406926319643)))))) (.fork (.fork (.fork (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 114908697059465))) (.fork (leaf 137997098901619) (.fork (leaf 4588027) (leaf 70927023825015)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 118208171548823) (leaf 437334549187))) (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4506031) (.fork (leaf 123709622509721) (leaf 76425118900227))) (.fork (leaf 18143888236565) (.fork (leaf 128107132035209) (leaf 16516663028424859803)))) (.fork (.fork (leaf 4538777) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 58399683) (leaf 96218744217647)) (.fork (leaf 85214097530891) (leaf 132506789388457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 458543538941) (.fork (leaf 136901614297269) (leaf 655))) (.fork (leaf 67623924883483) (.fork (leaf 53959077) (leaf 473577759523)))) (.fork (.fork (leaf 583) (.fork (leaf 101716972740661) (leaf 83022322917507))) (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 48856629288))))) (.fork (.fork (.fork (leaf 133605897822307) (.fork (leaf 55073325) (leaf 4497955))) (.fork (leaf 4424105) (.fork (leaf 58384761) (leaf 4555177)))) (.fork (.fork (leaf 140204713140347) (.fork (leaf 4555201) (leaf 4506001))) (.fork (.fork (leaf 57729259741193) (leaf 101716973494325)) (.fork (leaf 138003407855771) (leaf 105015105871919)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 85214231748619) (leaf 16079778123998781467))) (.fork (leaf 458812007165) (.fork (leaf 101716973658265) (leaf 665)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424149) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 455456154355))))) (.fork (.fork (.fork (leaf 635) (.fork (leaf 35737953558581) (leaf 68727329169461))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 80823433846787)))) (.fork (.fork (leaf 16516663028425121947) (.fork (leaf 86322065793051) (leaf 56531679))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 4424161)) (.fork (leaf 54532587) (leaf 138004481663099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 55401045) (leaf 615))) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 822053845287203943693542785036) (leaf 141304358772929)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))))) (.fork (.fork (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759))) (.fork (leaf 99517413531813) (.fork (leaf 58186665) (leaf 141304358985975)))) (.fork (.fork (leaf 54494462076) (.fork (leaf 645) (leaf 29140078370853))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))) (.fork (leaf 132507192058031) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)))) (.fork (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 137997233119347))) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083))))) (.fork (.fork (.fork (leaf 70926889607285) (.fork (leaf 124808194449539) (leaf 98416693764227))) (.fork (leaf 55253571) (.fork (leaf 4522397) (leaf 57088803)))) (.fork (.fork (leaf 105015105675311) (.fork (leaf 4588031) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 87420906365063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))) (.fork (leaf 107211175518211) (.fork (leaf 4440573) (leaf 4587989)))) (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 140202833862815))) (.fork (leaf 4530727) (.fork (leaf 40134925950983) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 16480616639220310139) (.fork (leaf 4440557) (leaf 120407194820635))) (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 4588001)))) (.fork (.fork (leaf 58384685) (.fork (leaf 72022507970563) (leaf 4522491))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 4358525)) (.fork (leaf 51944013910) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 141304224555201))) (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241)))) (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817)) (.fork (leaf 58383297) (leaf 85214231765019))))) (.fork (.fork (.fork (leaf 15971660945005240323) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 67624193450011)))) (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 4596271))) (.fork (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)) (.fork (leaf 129207851311203) (leaf 55056939)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (leaf 139105067163771) (.fork (leaf 4596271) (leaf 61029942616163)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (leaf 103915996749877) (.fork (leaf 599) (leaf 96218475782191))))) (.fork (.fork (.fork (leaf 85218258313243) (.fork (leaf 15935627749403353115) (leaf 56138415))) (.fork (leaf 136901614280857) (.fork (leaf 671) (leaf 54122937)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 74225826193411) (leaf 4440493))) (.fork (.fork (leaf 139105067180253) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 5218380)))))) (.fork (.fork (.fork (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (leaf 67626341195803) (.fork (leaf 89620063739907) (leaf 16476099295160590435)))) (.fork (.fork (leaf 87421577486363) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))))) (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 58384669) (leaf 72018749874179))) (.fork (leaf 4407803) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 122606218076311) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16512106102483017787) (.fork (leaf 56351433) (leaf 54335955))) (.fork (leaf 4506063) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 96218744414255) (.fork (leaf 4522391) (leaf 55827081))) (.fork (leaf 43488321625) (.fork (leaf 827006209390692394298373619726) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 68725718491165) (leaf 38655893521))) (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 4489627)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 48185458718) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 55024167) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (leaf 140204578398331)))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (leaf 467805692693) (.fork (leaf 141304358969537) (leaf 950815326183454877938036244544)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 681) (leaf 123709890961617)) (.fork (leaf 96217938927759) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 475322802985) (.fork (leaf 4235779) (leaf 55777923))) (.fork (leaf 43085619283) (.fork (leaf 53746059) (leaf 138005152948451)))) (.fork (.fork (leaf 4440451) (.fork (leaf 16223910910703919227) (leaf 102814740209691))) (.fork (.fork (leaf 56711925) (leaf 133606032564323)) (.fork (leaf 137997098901611) (leaf 58384695)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 66528037642343) (leaf 4522461))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 4456863) (leaf 141303956119745)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 80823165411331) (leaf 18143888236557))) (.fork (leaf 16512158879041675419) (.fork (leaf 4571545) (leaf 56498907))))) (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 124802288148579) (leaf 133))) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 54483429) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 478410187567) (.fork (leaf 131403384971311) (leaf 135804653068439))) (.fork (.fork (leaf 85216110813211) (leaf 16084264681195659291)) (.fork (leaf 55990941) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 44025258081) (.fork (leaf 35738221977645) (leaf 442032743119))) (.fork (leaf 57826173) (.fork (leaf 134702322065461) (leaf 91818415939715)))) (.fork (.fork (leaf 4456897) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 4571551))) (.fork (leaf 470624609051) (.fork (leaf 136904298930389) (leaf 89619526868995)))) (.fork (.fork (leaf 16512158879041937563) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))) (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 4456929) (leaf 72020360470531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (leaf 55417431) (.fork (leaf 4555189) (leaf 41743278143)))) (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 1178595087880760525202285363292) (leaf 84122371432583))) (.fork (leaf 53188935) (.fork (leaf 87421577519247) (leaf 57252663))))) (.fork (.fork (.fork (leaf 141304224751857) (.fork (leaf 120406925860891) (leaf 119311039013061))) (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)))) (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109)))))) (.fork (.fork (.fork (.fork (leaf 66527500509225) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (leaf 4473271) (.fork (leaf 440556167885) (leaf 29140078338053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 4440499))) (.fork (.fork (leaf 51132995575837) (leaf 99513654517813)) (.fork (leaf 4505987) (leaf 4407707))))) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (leaf 137997233119339) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 50467438656))) (.fork (.fork (leaf 128108474425541) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4972590) (.fork (leaf 467671458581) (leaf 131404458745903))) (.fork (leaf 141304358969585) (.fork (leaf 136905775325399) (leaf 16404006515675783203)))) (.fork (.fork (leaf 460154348287) (.fork (leaf 679) (leaf 96216999387271))) (.fork (leaf 54155709) (.fork (leaf 4571565) (leaf 4465183))))) (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 66524816023605))) (.fork (leaf 4555249) (.fork (leaf 4407683) (leaf 4342045)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 137997233135739) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 135805324288227))) (.fork (leaf 100615985504407) (.fork (leaf 4440541) (leaf 92919001391241)))) (.fork (.fork (leaf 53385567) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766))) (.fork (leaf 141303956250849) (.fork (leaf 16223858129850556443) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 70927023743041)))) (.fork (.fork (leaf 85214097530899) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 67623924949019)) (.fork (leaf 441898509007) (leaf 57809787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39058595863) (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403))) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 451026428647) (.fork (leaf 137996964552763) (leaf 4473337))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 58384753) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 40266702889)))) (.fork (.fork (leaf 4374837) (.fork (leaf 139103322218709) (leaf 52642485))) (.fork (.fork (leaf 4440477) (leaf 57072417)) (.fork (leaf 131403384938543) (leaf 85216110796819)))))) (.fork (.fork (.fork (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 35738356146207))) (.fork (leaf 443375084243) (.fork (leaf 140204444672215) (leaf 57990033)))) (.fork (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4522453) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 5218508)) (.fork (leaf 66524279136309) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4374835) (.fork (leaf 107212249784323) (leaf 4243741))) (.fork (leaf 4211019) (.fork (leaf 1218209169838954549289179250796) (leaf 87421577420827)))) (.fork (.fork (leaf 127008827564131) (.fork (leaf 4538849) (leaf 72019286745091))) (.fork (.fork (leaf 4440571) (leaf 43435608825863)) (.fork (leaf 454113813233) (leaf 42334217674757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 625) (.fork (leaf 92919001325703) (leaf 822053844696854088489839919116))) (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 4424089)))) (.fork (.fork (leaf 461630923525) (.fork (leaf 445120127705) (leaf 127005338443943))) (.fork (leaf 58219437) (.fork (leaf 140204578889967) (leaf 649))))) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 139104664461493) (leaf 577))) (.fork (leaf 99509359386645) (.fork (leaf 141303956119769) (leaf 4563499)))) (.fork (.fork (leaf 70926084202601) (.fork (leaf 4522395) (leaf 56875785))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))))) (.fork (.fork (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (leaf 72018481422339) (.fork (leaf 138005018534011) (leaf 68727732084829)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 117110136348821) (leaf 4440501))) (.fork (leaf 141304358904033) (.fork (leaf 62125695688749) (leaf 86322064891931))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 106115557138605) (leaf 4366867))) (.fork (leaf 46173003905) (.fork (leaf 443777786579) (leaf 123710025113807)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4555261))) (.fork (.fork (leaf 66528037642313) (leaf 119311441272983)) (.fork (leaf 43433863536647) (leaf 643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 54429248413699) (leaf 138005287166179))) (.fork (leaf 57629541) (.fork (leaf 4465183) (leaf 120406926254107)))) (.fork (.fork (leaf 464584073995) (.fork (leaf 47380054034) (leaf 4374849))) (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876))) (.fork (leaf 62129454243913) (.fork (leaf 437468783299) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 4489631) (.fork (leaf 57432909) (leaf 4571567))) (.fork (.fork (leaf 141303419248833) (leaf 99517815234611)) (.fork (leaf 89619258433539) (leaf 51129505521691)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 1105924)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 7129))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 85218258296859)) (.fork (leaf 16079760531812474907) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 458677773053) (.fork (leaf 106115288703129) (leaf 657))) (.fork (leaf 33538661785629) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,15575365796859954,868114404225655702935146564,65212574134726567180014444449889,127596536662731886694,955101107435453978611820,3961659608259595000986059673710,958347734392426859696239,14383355602767993,65224772192703983350294616576143,127596536630518583446,116292382422731106390167,8451416384296620163979120794,8448998237527640862274719900,2520761214370643857659362973193361171407852240965810,8451416384296690532723298484,559878120757257931113495510918467796,65212629745314269452956480934108,126803903128046244070,147384471783,78929162243978103665840319288393709218534827495660,8212023098997335974059544821,3822993396831870252159535780086,4476666847251496850742610890999,4476647504438383016675815592184,36775956729,38923702522,40534511867,44830003452,45366939901,49125495038,51273240831,51810177280,52884050177,54494859522,55568732419,56642605316,57179541765,58253414662,59327287559,59864224008,60401160457,62548906250,64159715595,64696652044,66307461389,66844397838,68992143631,170744811792,968393193505261845844241,971639856491031745892626,1895449268499,1901354979604,1907260625173,8451390126077147916300030249,127989809984170758443,70363060031578063471875343061301,15624128417435973,15575371702440262,1038482444534174224814409,8507328170868614942659023204,8451416384314775299976958319,567325449876820817689173205617578385,303476245283290184458277270,955101557795416715661719,65422842598988617373563435979166,35977850630873488849076213317991452792426921,1761687081386,65232436786385990002377797505455,120541450673,120540664243,146312696245,170726461878,150605435319,148996395448,145238757817,93546141322454630607524528180994954336668687929789,147384996287,955102134256169019085248,162678575553,36347989616469660892603713550520770,281811021314179117142555161706762604995,114098213316,121467850038112489925,65205003841244140372122434376136,118260847290719539658,121467608145554379216,117432083801528930783,4480886232054729194745616367307785867760,281815159004974887521045105129060307442,4377205961605675264886958593551009681911,4377160366511079666586123564623488717310,121107518086383866367]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 222578499765931142443617333365611323000879793424399738632819314961551562776990464787090013500986725119427832633065667759807976419330038652191155445806844023195619095339872355675622440065208648412589178103123020899449389272878145935900606724332632993887034966131057617973590151214196692283055295968688809853540206948636153309823164018894906573782836148456381460486199164002452312552319886084588321430237921447386449983137742164134261715627837396088897532364058080469445126623120721838471338858444110673816138177801165792902047540999721396809976763811852620935006922537371614914863160009739316264346266192620028463206078525686149596447257677235292842186649941669710753572265524788937308394315634335732284161206170114452994786771924154002111263390163702541675900310958861977230843658386483317404580535811333800495263605171237776305150409689551590983629201863120858094182188108276480196451990383026538775327930949606681955579647507057764574141474406063005655145874512265201354820216483880514131508441369821643239500965585605325404048431032227261687654916226905306116192801485545905911938951019785254315172438424701663646514840722654154781393273360376057652390360676766691622873683437567973191441847838435288701052324488443055577870999836279166002569923019399550998426861754373177152071179237371919208336205059126231780446021689012284072818058249017267279639018314802231247418048197573206818291486318916919578530723771832674327579598378908347937116322224424133160372519800875688669117769465009479221497546016726601164399838518495879059865539029455532043015156155235741681499459530237553506350415857796404344691314631627035168867618942596022987298138841873137789474229395822191578261184041601965252600412041427966005056559234562551522401088016871220119157180261075657892141570997964138309612268162977204037772733073563601691887453955193580288903104614262961623211093515039062529872789783699329188953674381212976183944302615079581981922026851755316572309470833336793329633113810887794645270065836280825899247320834902827492680284583624514357517403611539755070029074275263161630336743514670786608309162842307994586712333247364173616743471913973896168689251263722785567762056273313879940374415560052054541436782410184956727289869678365831679484670348590041197532846184074999420923376849443272128580995761652416975414584577337835161325405216054235542190093271444623861211812261651620740130412631800231958774405769393958738233844966595298759531859719388180958169413672435136909013136602889650224979404943728031404317246386485807518950170482514782569927281909382892624124339780532285627929329414533038561420298182536665032026662281960241783779033001795991625687661845341150830483789633718701593399285213791515028682340341951003637942131438740767193986402995219069841579290568078801767300646500725161019609937216659611094229355216620113191263741675712379210158202032724641988517113412603413291904642146296996284796166824471590870570725029303005509435570722435760289560829853213037408240310790886197433115158009528857574648705387183534494180346009088347823619796969554571754007292759305890858510453076800436844997241403210135673696104887503939748902144897110075541550679143877958)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [121503834853592470016,11010154433925007728296008676029152534385249456906875015691,252573684006177816238196290913606439467,65224772192703406889542313153070,66770408035140174480832569905719,8153984033592630577723019834,1044975734498907775701565,567244319581955947308330195986780758,106551312390378831843978,148461097630,150606221984,17336340923218587946995464734906948987864819886379254256328,1840079803081,4511460428695014610265973698532470788825,15324652449207013,1797660381928,1803565961961,15320253865825002,1798198039286,1798735696636,311057201673539447808240220712296157950,150605697791,148997968640,126769088193474859778,1846523040515,121503641340619854598,1834710438663,15223485031093013,25151980588367353846827924534792982,14682447462109979,281811021314183953288591506789509632796,337644682622688423273093138116352283421,121467801659600868126,15421421283808032,15131114779874086,119089606531404501801,126764729727234609962,38682501290526603175637321275183071092642608,4721985020816235739213540194724495856436,3268289863133344097525284803381,70581075010332554258768285504313,1051739546661867618931517,567179788214572678761046820105851717,4615343940339763719919879951174,148995609415,127197027064102097739,546815377375663097516030065100559197,148458738526,114098475871,14928779943711586,122296565148254540643,127161046494980150127,1051739115552189626389360,8536051226968805609590756211,8398524109233535368553403252,8345329897430965788102202229,65661221013495391442298002838390,126372767029025149815,66750630008731279147534376866680,1051738754028333201691528,128386126751916299147,8451413137669663191098037134,45110495644783211040979675639321487,1041729071504341245629332,121503834854666343318,319034273459795795980923271568899969943,126764681347112178584,123918058929422537626,4971874301383395579727426818971,124314230557874656156,8451413137669733559842214813,121936281575574475678,150607008671,127161042247548441504,3367337155829698736964179202977,68800059097207241285037682955171,69235813985132034476676201386927,20402607027,8533844405090736984523903924,1870148244405,15122317612913590,69235813985132070505473220350904,69907439983678096490954147075002,70581075010332608579074835452862,70581073804653415921418541831103,225985960004830868458990729612585735104,15623750214063043,14981562944295883,120674974606304744397,69235813991036703948119510979538,4736615763168766612058005986942802564052,4692738435204877347167925724912848835541,65443336313468968690506807743447,133427139544,297762730898501753997618637309108786137,118358399674219322512347,135576196060,69235815202176403069772645077982,69235818830280045900932190639073,549169008486529847832570688017601516,147387618285,14590089022247918,297767761025218769955777777254577214449,15623756119839730,121900248380509000691,54762345460,76006292801014731719675900597689718104484476097527,9278111914186368618124499584678938260579685369,334986226591506927531424716490396046331,281811021314183953288591506791925552124,32534807464790994680689261532156925,294762506615018189278989390706736351576338830335]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8347029932051864448578088442097703066498607664890185885352964442885938798509291632518805061070898656811794412147653953821191609865753939606209474426063341733849410238381163273053183425375390995025161868530010735007263140059703347967922492436649603253385153408506490825652537040434790081862929270506374847430026035305151680314811229889225190594146773093899430006151922720001795842513073510714890740560260498607133940869756189709917080255857264718232176215338225628240370316575404149561455387977636586368784402673572805895021427406867625522810318526909768902358001565099187952859337169427859396515532881824588847592447079104382403585046986254364777101983349262759817622731866648091508544560972081915137598811480725336380355147385702411845026019040804056549758244758738388229356918643026243236564083802532073749074782907653188785353316512804693106789077937298168800492946380271100330933939590267023546887500746659299848542071119133864906585069526678896031140321013705629985727507220899530571171625261015416562886098806941643649407384866495924945624770986417453706733139104344067626466585843360808908346407188656777646279498360258150563797058129808598117135452277271990674511737898632153315709828595222549391054193964618549487247705210701175245215999986875686159725310961129955359248372180445844944233515920625456630407821158642829172266621440899930082731680873499112159043421988840037007750142013715826991282038688389226623049480938752458255685910136643309758514840283790683080127991791982972190136213385876497641366566624528957063910381160065719989858406484714920185256717975992146246427041688499536821687281276540603577141289961385756339071754424074400709557459100871881157162657274043671371691418038747134096188825671897334212756244954677556920030926373735194716201366173966633761384891344192978888542850176553081231010613284751601383905775415084809894825088478745444779311475555275807518413998609189008096418264026698505185500945715015608260478706460163235613550897436241659884127650819258652800773525701979517248501194763506381891098296616003919700982251051295917610942738741379227266920161890549497867114033434273580746023754565474068949654265661887224929197783001911156297681249631011706035295790359574949712538378490377966497864992561604190820086871321131543126025416936212137440780090563481255284910571459866330219283313163567630481999947380653212123484833011517911400623511396008687945686341910863211075398565189998765602911821145448577722554848134005388696190154530495398669309054012680881652520035516508614587071381425659408782727466508493521444363202850423572347931740188445204968786918122700427638904877676946539965258563492177833341622962722892181599179108345142113388744831826426109569217084393349933745194074559826641022478743893463294902122707272651412463316816083526384597142858809418047029545215929172280715910970034878052941904355459353923489883165390454675236084430872380799217915208856656174362405170472158433934934136397985112678792573928171783112370784051965762245752781289554224114410465307727955923023740441470114198080985912823815897880049557175635248786381821157031523239873485452577174747660363884207223137266264696735606537053920093886786561711227747383685381090712195423243166592651371641465718367744492307160)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [148457952264,14827588903343123,127596536656289436696,534384122227818504825750915727332385,546815377375663098038447621875536931,36348613544294975356125141701497893,1038482426519775446144042,36347989618887512621907166960292908,7962950731998134565216293941,1798197318710,1051739561584473791108153,576495316749756603471949587488773196,4646336825053666954309271387596708222029,34400759437766595860423767918941284,1845984662630,1038482372476579113145447,1845986104424,546977864433459540506284932137587820,1857798706285,1031663868564554741027965,271180036934751020713509114522490377344,1031694024579704590013571,188762951406608727174109169737261257860,133425566853,2308641085631612934034811810755975228691593,546815377375663097498015666591077520,36843219267795362675362925625846749343093920,65442727014413161053036656825508,212692057483966287548131021742082004137,7932994252207748413214790826,8451637450077511537241461934,14836409692427439,8207659807779973084289296443001086775107261619,91719353473286730510030077270959632188551960040630,69927251863552292394157164565688,8207659807780135383183833690955486638293357754,311059554541992192645243296406311113919,4437086614293784211702045218047,65442698000193490301936463877393,312791306084509859617538126941545086249617014617591917218755837994723776327364271437829611319775435109119560266126828,961890536075294134081009,4991683760158820886944415487474,66769769722307417956628325045747,111273696887646986540533,67225283297370470071189391906300,955112204304935819515390,534159074525797095929826228368938495]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 57704758480119584102807763380882187294153575524576787287800820855540884522227319590494983119715449811604744551515041746132126335951383079251151536220204304079367058658833662712542466977127351429541590670520675241205621010840070173584420471293794381043788513181443894893159970716088349455767841331695272913571567657874853518578160252255288162098375748837560887309359774299708172236981589373766322468703446990690383793809705372218079895767853535731470291684655403359132956078691743778245875810153501900825199792384668482435436640166252630163443332217185781365876333096927971968515310610360835161115993141495937929552153362343270082666236870433921663659503752309833074574105522592057186652185633358727845508161707776718696991515096378070995899116020356837363136245289527957052984609802543740851475486172576741281095725862728873118941370322611941015540366043612905179942469887225387376895222512882222541666692659347117731746026868067721128125231223709412579575077151730960444524790158679273742486481581842332171873992131678723471063509636951614550962883634573723926402527022387652884168496372449922761213793913682752088713531894646781903006038902567979151790090496704443508253672486252762014626390240567283575889597970657882452808227511097543351537948128562907423580675053624654854548372787473654816057274269453238779643157749083952017310682676083489021780928336683792009773805893375697221727418543230568214249795054498853214157813089548741874053181414561480776014975348216159104074666689207610508859952774942759105347380964967441049754779053624873201270158317759108658768766513606278625731434041583626121410067857921780741624232236776121039561478203538540231828563280028590232727194578440699388346229648347546794484287641993367400808569192301978395798571527927041720218890574025532853161664835041157818643396386341419049225612939261727276584622340675366608723032403801531871762543892909546776593299382080027535482153036733766622670062701302528662355433171705114935876449507467023410635848909841014892766365405815983388429654256017964288171681275044226721690066974625201766165961616161099214384877807154277266400215549737113320453565418959692639209363342170032545839880109182972875026763488652046244938295711241069780245193650124160073567117568636800433164731707052622174108149747213528374734478758900191195794381760539257359922984688788156890842728979333373141344889495153607069215272097779681529263808441707885365580826396580094089567389316361415054578400586286610400425682155273890560908473731176288989137586629937693585181666618105932422052655388271889569243398275513576846146065734819607363405374113698221558952342409635909014679297750297242373667013525736224419829867977536926611132501647363678828687539137560619573595961652534222872329376557293448428607132916359424684488409850515391943317610288619648181158884207433043510731042749198393788709116880639277171969203460006040820362552676252821402513982701987553742040646072857313174880962954052196036138979606483078179265351525076460)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [128386078372599272964,67225283298551061691906803209742,2463372205931377650703906248199211894749176329770554,2472506591164653256699623586803573708080684690675263,316485093822000566662521557838402221201440097077769882884711767254948213251873761580293560175314702475486176611505743,147385456208,559878120757249813249022404493907544,2480179474760683034263248623775449149475219554014823,4338039321449963725856814863976,536268841294414286493359823892092523,274454940333379726998607479,37971137029051781328765050830296696,148459984517,123918058931033347719,27098230256904678569491392761140875,4912455596463784758257938601612,36348613544293647100473241506715278,303472702211391326654404243,303467979844908465599125144,69235813991036703948121926899353,4480847938865397509985315838712201975450,8451637449356935600889206427,297762730868785148278061427591389943452,297762730898501753997618637309108786845,40891873363221060489675868710016671,37970849813664483375029323816408736,34400759437766595860423767918646945,36348603640773775629367404450027170,25962752096817538778953089885312676,36348613544294089912409603643020965,25962742118342495460176383590799014,3644650234838908665822849799849,3307908780684086572791647114922,4991683760158784831759117457067,4991683760158820886948710454956,3803107770711898492090389108397,4753961791930654664802058639023,4753999269073784576075503769264,4753999269073820604872522733233,4753999269073820613670763239090,4635142516864261006841076127411,4991675297235325671585865275060,275168207789067939686391908570921539254,3961620920271913868842934474424,3961659608259595000986596546233,3961659608259595000986596677306,4575714140242945341170752362171,4753999269073820613668615755452,4912455596463820795857493038781,4912455596463820787054957565630,4912455596463820795851050587839,27585315112239720600590357585598145,38944613459447729001577547798943426,8451637450077511537240413894,1774036621000,1810011363017,1810548299466,1834173503179,1881960847052,1894310385357,5486784809631421341623958738638,44785719597174923942692205560665807,44461201043516497215909049540089552,44947978874004137306083783570953937,366884939498227134916754595730265315026,364226483506657303170946981609704625875,44786076203709068153779755927017172,45435113311025921607346067968169685,372204610532911740553959383720701826774,38803181887362579871762539768573828396357335,2885697494123683176276423204935830140753624,578212002633638396551788109022762713,38803245693227757678421519636638503999543002,2918428407213271075427887035313955492239067,146312959708,5397653126802873961831221794526,44217812128272677170821682524657376,44217990394058842542234905365321442,44218069622222537542325996582737636,44218049870799285927118155486926566,44218168734806821381909232891008744,2836696833287068037537697261465655518303978,2836760639152245844196677129530331121489644,138791982829,145239283438,43893293574614250444038526504081136,359574185521410097615783656898723419890,43893650181148394655126076870432500,359576944572955039761373216648038553334,150606419703,5556109451831402637018309695225,372866465479259256344821727501526865659,45516064608692549449367529447626493,2891205817859595998350817066719414035322623,144160364288,43567764709544059176629656340797186,147384407811,5437267208060006130627993769733,148458936070,148459656967,5476881289317138299424765744905,44867027501375695995801217406473995,44867086978116139380684467528079117,148998231822,45029366006368604359283886634178319,45029346254945352744076045538367249,45029465118952888198867122942449427,547221897164575450549104420306556692,126332283006326478613,69235813992955435547764557420312,554279710154139798683449550432212762,123125328637445150492,124314472455802132253,127989809983096887070,8615846824533484254498002719,118693294010553800480,119053577582696929058,123125280256248846116,36843219267795768795858137866298572786439976,557849434051423121280177462063503146,554523564621893003380777224298436396,557849493472545007086517048278357806,561419256983909586887471350719551280,124710789224084608817,125539504332078913331,125503519518209742644,125539552713275217717,4586521565253371375722615702271308928824,127125013299914676026,127989761602974455611,8533633080181671171888518973,119053577583770801983,119089610778836277057,120710959421247788866,536106255205041478798066194369845059,7991968198422224904444122949,543245722803021975134784728443492168,120711007801370220363,543652193074331871110774166021543757,36472992052585609469737219363277668569782097,2967424424514961720574726897470906058250068,3010980567480841843898038847222172389316439,4476666850645769824497083455321,4476665639506340921022762555227,281816538773390250736671363617672763228,38620203875944978200125131056846686,34401264526975211570229864595396448,34401264526975211570229864594413410,281815159004980933183323050757121480548,36348613544294975356125141701498726,36348613544294975410179333151954792,25962128096456232452716146101065578,25962752021863695240988312292726636,25962752021863695186934120842270574,25962752021862809743218582783793008,26773998937976510772478590708946801,38782482959815115313539482408294259,40729594281769217737377141439010676,32940752769725387986456499514873718,2221506862569480368939064468023699483400056,3005520094411442905564027346306787143686010,3049100169323353699370675084865398802061180,2967408469316297797656129390274429104002943,362234994638955640049776236956856424322,2967429742643968674291387691840130201851781,2967432401262328468139465179081774431311752,2923826401698396404566079134471789784668043,3021877579969678622293605116270857345144718,212681753306747125441132805437084669841,1132580026527031615610719106473673085032338,9278111914186368618124499584678920667051333523,6277775275733387951605949695092331403087179853724161775509,51427535046832368612803520631548677414194703795435378766780310,536268514478243915729428002826721193,8615847119627069160855279530,1051739150345100409542572,536268841294414287069820576195516336,307068544041378742125519545134162089905,220668399459952862018772237913366632371,269850890078505622205132797574035642292,2447661063330048512720323292452462393105862191323068,2407469768303428076839559611747699690166747995936707,4393631044447306821267556670860109387716,159846166259418120406864645832629209865412164065969762834386,7879802549162350867030054867,69909253375505328485190044751830,8533844406189608695457748952,271177440578341782070598846770808887258,1372732979489838561753314787516520535555443749035060507623659497,576495772311708179106422151288788970,69691375927705657841269740214251,271180036964486970131713954655714940908,36717958135058180939997851072560095790471149,302791629366084795840906126391521210595425753074,536106185847752378729065628175538175]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 30948069203811704423216473155510275130581444977076118787427908877349177527389175718883074041257936459077157699437868844654130401988472747251760217738493274603917996232844792427006302029116412661408337078811982321979270175773634292421685382640188889285409856880472316358006980860496617552948829064584765570121589399194361716536389182830218609364141427817322039986033418883315843456584894174618956241920190315016488634586368281547952935031921315012613429399944199847002053264142813935605799273044307455311683858735204585679495687423922596774463267493920251259593687841486969205784338151644768467539699574474698789530779451352268230045283125246694616137426622845056827296516357655832666816486966687736025818488329255285367288892798709577194538250723046676324062371396336649279018700797528707069684363515258298138466849276750031404769634452279240946120059579379582051663058220170742429870556567211218450673583886014752814375734674565625449020098529017201176568706623813954917721945936747379020497154057210687539428330247506755762811983196737761586775749863876144518525133030868383478411537102273724869398493087127988792954482199418854067776857944567806532952683362647351376268842966683969289030778140145406175885707009280532839692750667651685042163695522903376556217479179333479681629627154663862586143036513305485449357893713474246401374272310684353430244901951525431338775453585098705831936332094368450442282803909544081422884955746399780991743753166044555624705075146154763652952893101233444179492052091019160930737804434207837963492240484184431532485946433439111067034164204896768967173954628747592049480077287518150502507065598681779459838421009680074768607113350867912129733275245662340808683372441667387776347972660152379632635469794305718295452621155377766692887712602204873340939775962011043366437844304493127104901991409840947161256753047967450550620508989752306104811704172318936268400580908471381229349020271233693211507730374123983059565230339478832767977432985746654835691900729131924524851699769743689089002342952688761780151353480944148110145681821423603577292442969831114160538036782517743414947398208639125998605954770836045108375650120435858907594876243345165893862021770647367002136491246811366865147258355943113829940231609974143293757032181223381441847012162947051374318099088117817181257196556448004463666925323848091886972255612304929854076351517301767987645205789859155603802828633467116178095807034347067854643039725196927056024402669319213631159479981693938715263715975321549337234822891214184344118942310638847930427368310967154815266262270974229780390730298762233240065623839434986843148894540202150137311745402394808498228540414599040499664273102626365929573977419966291131435675292833704638000880405642527249089660128146318552533405511259719974621957286022717360098001426484027562759434259497332697244383378893948056874108815386910549236835082707497032306997139019777485927920306966238669862337929295268975851531602971861639967839714217330276180250246246080671686488400326868316689378395529606957494702803767680343667054342976131706456128743106287927173315447011514697733314739488276258491935178544914182157268838374365083700011814198546181525604606743868664191301776964351828251377592172756615655002718176212438340431347500829314138390833467566385621090085598780197572556362128996806490154480830065511360455577993955924799718936207761022745539148144318976633904618500220500748133373516003818238053669403967385251589246608980024730805611443966733376476657159961803339219579673468542002806040695082716656013773132110073574257737873381178087177725565214661973649957317983148446009796385988769328959979984)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [65442649639618210278676862441472,1051738321682768973371400,38802234160703069720050854289918312078743573,10005346179083137239206825704513470441249777844325100296217,314843668570594936916512836485870082025596557344,4599149231114205817874425158196218927143,8478009210553279853588748330,961889959614541830658091,8151553195445514046972729389,8615847119681389467405228080,8378088718297923307643627722587994306024989819449362803825397527156210196324964605721534840019023,93547479535966537291890929591956359349139234723921,37436641806209513283331244015609104765655124,68344497162750221343874805241943,36711272116779049321689354387828051072358497,23684758059905810418489893410295223799673428066,2528409028792560293320914531654972092028877904386150,565232676908339335781865885956937858,4481356459755930396146737506885061154955,35977481770104668449321094406041303607515278,1051739150345117590460560,8534839054684247048303483029,1051739150345100408494231,4736713131391332170481079675160967387288,536331471165347983835383558224058522,36711272116292271491197582010808023988148384,572681550304903623136531133438466218,4691530576890657069888718364793693280427,35988370805846138451123387977271426370607276,70580908382810644895949970020527,4722649634814009722271933780220228704433,559878120758468183801602772959041719,1393962083591657975272665940582864705296569,1132580026527031615609833536639751930812607,1354612163808213540377919031272706220780644414152869779999922370,212686864563100137711684613937781184708,25962752021862809779258375456331973,559878120776602071095822210579634374,281815159470450015470008697354968144071,44866611522087620568610942036580553,297767842768886324823196557418796849354,34401432944848993723449451262187723,44217574414771062262949809348253901,281815159004983351772886099363722729678,8424816769656296485252339919,8478009210553350222332926162,658560318515705160008296009703722559315198462221195476,1038482426519775445096663,2528409028792586879828020804264611643439141963798748,21329316766639131689906262615240705794226557769920649441,1390409297976709379806737592977690756525846230651772314671225064,8153984328740476376199305449,1431544322677112699953137046616471803778562186766637176822274293,2464468332159333290649503320223634151472577061689590,2448391814148713963530388027551967080981208395520248,1041729107541934894618873,1048517509358860717889786,69909257002875335211928843458812,2415424210763712664900197061250953437433021700610302,294817087559744044396636871868980779003093817621,576495772315336434556851234006440214,8507248038050211569595914521,65252272841234244872074148288795,8507248038050141200851736861,38803245693227757678420338630653635521321247,174750142718664865196536568658244396543790784872614413310257,4646863663891627600460940204167673256244,124710692467061365045,124710595710038120758,8533844848983537250784549188,2407469768303454663346665884357339223562613545867589,8369173125208409307160058186,21268923138627950267276329494016416511377334763762227535,11419244798079607619054818774003908577789778257,169727697506921505771493571249813424616511027589838822021469,8369173124109462812522027359,38803181886794910097021160862064380637223265,307071221517524085315119916800511416676,2529139779562258984449907555725712530928425913915754,4677450348870318467740678905837886708076,20721069747036185172961045594690267210692234363556436336,4692071856823952525224060317288225380729,316485093675216655239156981095309683902106532866789723577941775335742527531110697510630532458833515076438132672010619,316485093418340325016951082306000043947612167424049270544401414554050152964406760708189453668275775280701619101079933,172567327356313205476766298999658166137889852662438702782852,21268923138627950267276329494024885042862877121948162437,20721706229928632769135362788915068661351918700638771596,570911811031784087508575155484432783,43392427881978171934916727153709390493282453576003962446289297,69839950127948715140766652537939288211040565570692086520059974434647712773669012136670767818104973681383987010259929635244,10750195229504924530901847606867394449476000176,6120725739830841072707698697828279287945091118635351350194648142139438957435319,766329989535126038794415965960668622566054288566360505,172915755168007529703071542366783894052607105552450516322901667801788464402166154193007636029913560737914934879581177195736956311663037032305317222908,1818538761652607167235557233807953257503231]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3496254026980099028896771942041922627565852452840805482054460457466414818675659663122389018843901221300654991699437180241457365101995665352928017669838367172316220010339612766351395665774003893915382013365913053589261887122916728734823406631880030119351740348944046352704173787084382949730339483847516368570732515602030902875454061931672537772554345576267280447732763748763591497956291213784839415548531030298345823484180433095090216953033182031804404799833208589103074103160279384870230200846039590316830803903391404972533036946821064534550271601162503144744697475017394674569679883718543548458493717915696934306435707488460985390424812014490961077860847281043717570324800837458161683532310352122601036882079111064233674855932774804378468879767484194552201311931520993626454996360227634053743162406216563251447195996921256727018930043307203244627699907960578788562372967568681092073964667326801153045957113448475104500301931619240851104261528245349492807413745924420019823968749734165419925179453932839029389794336686868537513401815810299602398172785831461678014756353632566364046372555381754223664569883490185346492690955638679825917645839040946030616034060247866410531873806862204379422361670627133838374058368363208048775739949080537947661463125916318992583752777312750660583228939223159725758643277923791871316087203854503432415940377508249536961051483140847571025058662362592273321958908674539578190014901091403724687374677091498093182104140529998388773619951937586367837140198966966456277661810022333555845564378769390445143465914877959676927476668985657138683157020550738548348455706495147565660235247785729339596516613859093670117762570210402618931651460580649222622282578345639328700593137870203183992606833438765335075054677013632481985603512671831288842088332248114590745897346325691207025678090030442839319876063735482528771003997605469220484997048402085358817477981560767812897227469505465429757118639197931377777601991936309361498083117270897195204142729220490981451929841574286716493200164792777287087579414091843948057009409207296912754422224238686577414834917430241776109483549219377954804450462403193151534442310724082231576099914996516218159412957361702574935247854359486984056920560530824531752244064829712295624756664835081966270954394958806164621812665045525350912417595067744809335785383035276106782944114074259119340946577692310350851659517963706988421317474146827089958801053671730107843557897109354946369441132716479361458185615496628765361248280790346276338353038417653921574216938877830567494682185490971680139606405832013092725946114692770822141794859287111460221098779380821937592367780697387909843038638173655343241366338518803770897478292041955836449830732274842287867737137470578546185817178754082255977521183626731505484651988639789619946062769023467982069352711806158929783887452385495193089567460162913733496796093238951187659248653986813474916571505865731294231917813991190015377856265750613264989324970169893626262860071976878758736373345092282549387637023802604730624933267673790555133683322559355256022789026726762285017140553982005741536)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [225978901399467791160198382917081766562,169752217435575359644756891966792242473794917989042406038179,6277823168045916926624650235820982878591505646276712340150,3442984308876380223987423580378045380753281784708700693654829499646343403987853247294577352,4722653366836945422578571457546304428814,572063841086713341053961795014389667033525934101366326361148775672809335593667660070724340134130339808038455495601803933883208,21332292747296369292350735605713361897657823229410909012,4736716538915394298952778425544968346453,5556126378859164795056664386393,1897364677840893884362189792833733926459757246637388911994103848645048416902355808,4686347399584424575672070719146317461643331244227036142719446380903055365163801156571575420640376835685937850066217158186257980361,4646336825182543282235589098980732345290,28208221132369735120749038749016915045168873693363731299931920688193960328730864127087711919051,1416524173440123945435234203987919092435322160387108255984629439610015360678740756031401139269226119030164763689258741726350701110614777721699999754066943]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9026357561432352610307109998197847461447691372450143608737990392144840501156581075584979797405396501135343454312104273177591907129203932733013384289841645607018047150162322778665917865962917254675953998413180314669928804101318114458212528189215851655521131506536587827413601831297112519534481292949018038528884500641510229617195357704268810738264931878437897462153184467843732345987492040948292601203714183066105073523499891019273752200274204094784886777313659167084352123992730816926473376270806557311431519939848147103813003412065958172687404019069964126038767212753965155628684868390252938974814305592194883875135483265927491998807263277510087937456120608180540022663846774650347065797343050952633524525250980766864991575044767050234572156733173215688419804533191189239841577345510257017098480393642368819022905112925727106199719233345811030997551875038611062757482495096204151499829040796244277838642760694275638458099392716618598370194148099445603310286959562465812530877801199208934312893588043080548473943012061616248014554689338300795232820692361677869671750076100361514291788482953376030687737268585446531046321411603894524061026040731457085903255426122634363438637563099788113446619328994554761259126265671736927074723363727307338176291069017748168573925429033122324623710438333020932068632041685530170228410361051242614696086545209694139265685705463681566526179744793303543171595571082776690051920788747251914224756036848352458389846448059558258780279454001740670413407837229483133657958023970483070737103959825541196107138851844418038782522358947855712564114781629643013327467366880857027019339581606882720988624578433552364761145686955714983768494195514887023051224876119159129913580729471123128073227089235264784535105625610271370822019318161956449704422107704861499017052855900878780581106708528751100877612420768013055827682245960073508060612787291846891635458930942443502766858331800201268541065665565091084001140529889845714733726585958517844957585538837731042782271191594289150346791435532035194422019682242721346732606905977918585990711051669143646973381477732456467050985177921022925687034306218507543546108384757880521117181357360687056020233175425283350867887058420035906463317653663705150341620178834592022703948771916709567386123179589978900573861384233569112544892414915504450683438385492694928667311724249987783535512412582075044552156817779991474010968499519362440764705653544021965149795326236637568059357121435992425964798924300412928851647517082942686491480370532010419925805705663342737817715889398371001756294414825682563955955500318633062654984558283976551144119551390586376176169128505678148361266578069619106304543543533759522421126749569858395373962075217764317341323211502560007130952672181362795797425188139384850042575988617965814223136119925)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [570911811031784087796875900380322869,570911811031785120832558426624695385,8524415509204765275924828574275816485785334320386742448227834339034696453715378925871568401550356403404382247791467610,570911811031785120832488057880517726,37691405486731565201454063729830748486474983,70581019603985004606720223255796,125909638444,69699441624735570963333232794990,366884452631264963562583222862675189104,37691405486668499580465488667748787476864493,6155043909875246690897866794857220037814776156944098762227,2918428407213271075427886747050593991695860,169727697506921907201240698413235018505682132589852917603834,38944762043685252480997029288189436,8207659807779973084289296443145208560789888509,309093609858366204600626607306284290812632032913915366621471720701147410606253731919850396207272796862117089527307775]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 628636324526803117842528616575523969257714417627254155556683956287187976755708714729729076302747530325893496568430700558370982922708895102694643167398042617023443766210129407848110690546647278062021746591848333245717522092623178032074253596183104633623165070922515499339268534078129098741508515729752379955063090385234619705833434578289417805449378113153838693951989535930466076350935357896417787147239565166151477438406381471542098055869577679248073051004950911541894058033965516861967252999892039704791508142597272440773368836529232612416910301032502400854466121256126450527014848979456876734116814072716280015771995204892192623869608397437649848839664024369865661766019553814427653052716786118622884280403570630925965479211793828644527893331824525700904457304206734400273061504324429884059274943161234529623052609263719862526170422256390339584931454987500952694897508028763800280938884714731384114945524396532865032382501430996680701600121790115636782635992881715978911015496543098347449574018034736655847958259924958092579297452848306361803088951510344439393138053701004568028877945386005142808517229126146868068729801480311889648414145116703098498810105549080314085885680177407116877514637380401536254092736659034188311378283749977213125524635274161735701668439462282085792888193165970982780429873073748484715364147292192825411574884244722769947646610734134387551501659798861108651127842823052378348315731431105102105238668964883906135524611761645399350831762370157514211494665561228044360287496452232088861934367665440896851537421743820979818282908249450047058022192644259430053247902451873030787002141942150401706567074202891607371829371521248716868364806970952887584868499703655407982055544735199774147207831106464666818466231657813145027077448675619156182642892004346924737873346759767331976043410209068586486173922569623773357616489071986754787298757520493879830642087523290983591054224742257262234195367545015336715671275749999119809240847257822359415892403112672844345051233206433776230043293359628900434231080530962081631059512072806071247407224275964104626795501138124225567208368242619856987900101271375474299118654698285636858282048990072101235382111208553392308053943385202125312187880039949870038262257770812205062784765025048853731950601019668706156060235655808865775537467496689071654298616644442206330445600335829701826193680291445234181167341354654019697873402773358390218221411171488213198527362425815931348767717336232231096974019748768111815569451154827817573244203414942856375223626282559014195659081724525957754899410363513475208546690626093408470713610958222021035301742491919707916650551294364672995734788097252763500615801448312711485943468913570202383785278886160741309809866171275957928963821744732150091269159089941627354760443612792551329142832893006516044736292720748639362406425814570992244474008766259387787513692)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2603980011265027247874289103612081844196470689734146,164259753417111612857012236798374419652290341398312613158422,10985694372761876091243558691152077667683736245898246921757,29858252277920587064887309241851480,11577820488559841679173807396320144059606450259368002658690559745637,281815159004980933183323050761953779330,37731153547163843334992610371536642614477591983470658895737859911084213029267658413236470097935238623323513527948,220668398984575424452448907742681636500,679528484469175005624969197049721457440411370620984981,169727697506921907195796180542500003090268138870944626220712,546977864433459540506284932137590442,7880733741073656192465739435,985574720866067098689366765015788358442669,985574720703768204152118810611526589095598,65442650848543003074790019931826,271180767418438420582623331999615295157,34400759437766891080393138379136696,2967429076082324603288062675563905038327489,11169735358344089784498317927185855170213503072472467623963143544525,2221506862812869276928591581545175930642126,8589250751613829999698681564,1050912258466026196256283767073139299950309,8615833542823565050775150321,536331471165347834514038716812336888,64551335232726871148100455603963,123125231877737226004,20721134053108227753959041679955852875081281247526362921,8451637450077722649916710706,281815159094112616011870430549858426677,69907498015659915682935819312952,69235817621356081910089396625212,70580937397474190655024633323330,38433020481921093389480999546812918937984838,70580937397621764607614309736268,36348603640773332817431042313723725,4736714104946993145761260024629029117774,7879800040531506121725288274,7879800040531506121725288278,300739714525800978816940751025774007076557791078,20718713074575373658040483162416586802081787615861907319,271845137799605650004132390920220680056,578199712603116866558250497722916750,25962752021862662169265993644679057,4391782523769368449924198087377937342366,8507037007261728841285279649,70581019603987148333339675500453,4736724327786591513478630894235364532148,15503581737923246593190768509446492653684534031726276715971907819339807654266796104544771146512849036222434,15405032969267337648436649109405754337811461898746921967758426410311812618824458051075987167176008700895229,3971621164245460279932369248254,362234426592839871549865009257445629951]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 134325521294038235889482673494740685824386545709290077822771177811949564642881462246838599401648980546731018654370215182987489904921020188875606256110940167171465676247149407103401188647896291734506274638270546317152651641624693768189029664212507734826269776993472470497647403012647216113468599045749475131130403908605308948660361253458540532956094884590175034297378460716773850754813701435438148148575785665449823449069327131976758322992296718692256825133616375231659092507741399650045366839505196213535937061274539062383459403336361958686636154616348258313660435730174862842382843661855771743311028741733534625698322574134381509793600575960102571810240032523107252631529261573333283793527074308467089433209123025499805961822429787418902924819280894907153366200350989747580054396696001486740175929154743422490081766956594569586935681236983219602520845731342019731175471869968043033109499998801898356800262337397787377131736118085568222935675258996689540953232789713023332362965761632489498332931016274390043130608418193432585572515271655002703021228589344528422481234056528470905590493067082771029255459685048198790251524109575387827951612819461913294786881630860209696729142624078244441030702306123668329248392361945789361660360605326361416580773647219992912917075446378965161242676353610837300668573536145272813245316600201090765108791601315206533405039105905694063635692433245059081200879775425222377688698488564285806708045975316005401571927500222737186338165326629231665063328829588511135686045867260590381406030671079845645134068978221705993809067531435871570008756270125058971942324670415459005071005336610636426311553032164313846793076840423364129029828404424877672674056603899634282221362624944452607148770547942639684233047704767913015555885031292563117192744045520481908248337474777035798147104636758929129788309548421732918576142361156722226237541670642278810757999697599658805095931768831351895431553955694860344049696466555121852384077356735445635708304924038930787591786601039493489054492461288357308081171109916018589239460972319870703990252560051243884987050591814440379497555252480294889580918957468034183271752967761118753014785131228672710828221685561615790288600602344256073567004056257015759888047494713645289540987025200473759651422138533232047303246975292222336212639177011033127151518788929516647780929462856631178590245105127351347069542875489398050608663191764274606290143228296611423852298421821934805560523352481180819255103469736065427385837722769879028964646376850158197471085124897809711381392720759995636917762947988691335652946363730021224105177880419173960786274683097637583697414168132947763689727470059123238489885682994721447955888123267702734470673575564627912347943196335835013647129127713594850775181960299995140264887204713819254418441868016393070676410767354005644957417168143128882881594027492554971109978491925029213096952691872658217795854655862370107106965612671699460239918717341087659391726064027444784730331166334036412866667049792272077542773864286381199831180490187702847993690836496552507846325142189362142273730)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [15503581737923246598164790119836199180342897591472831670703581562716230022871039574079495478047031261503498,8207177065542196180011819020,578198365717096877491844785788264461,8615837084598515163938791438,37212286064288032692953225855205248040280081,67232975694721861198062869913625,15758912638531516278167549293529161722984672247804678415140323286821325967941215731963401309900573337821214,8451637450077652281172533287,559878120757253355600389289494290475,11246687603938542183511656550426797924300092446390790071186303852636,36711272118239452166819467100851403030110304,32453915510862602392203985082884205,334986226591504511008185324701949403264,1484768754816504719983741172768680247706303097623519362,40891873363220765323780489503056004,34401264523347696187571032771797129,362233209648263652449639572422368469235,11419337386788289903666587921644752634421616892,297767842154857184857697456816582467837,4209305655330424498022870950142,169727697506921505640825142352173054646574745990475601256920,69917103882853906500916520690145,169752217435575359644756891966762529494409737497257759384034,38313243082525688104879329962909655003931108,1037271317131926766536424161890498993077922607377721857134230943276278994140316722848659801451913812476950244073957,8524180129313305570764808190542515277511819595611643559306602777979191516651958614999949397984531916572692884203086310,129500668095365595880922037920837844286925810371776651899034010878199054174495426879582066055664147916851880423,8580824120582029775240297348928668390778295769861332762071099856146727015171548431292426565967590501811080268991275496,368942857983489192259806478193322846555629843659184573669952043231519200392296069236101101675860618559814852834721627989023498729,368943106131682348102526690450667808683834306572192178495199754995804592426873393466461955579674477466250776372344248000688792042,366235420883517489841219645348965578504697160990770482621009833530360626305969462193961980573713403659515042767889752325074559467,379096925812300566582428109582051171855598602502523538023411960491219465380263135738336861852028504241509777389048606784242164204,373681555315970850059814019378646711497324311339680146275032117560331533138455273193336911840106356628038310180139615433013699053,19787841759713334762035962303061971589562368502645498351,366235172735324333998499433091620616376492698077762877795762121766075234271392137963601126669899544753079119230267132313409266160,373681307167777694217093807121301749369119848426672541449784405796046141103877948962976057936292497721602386642516995421348405745,15960489665327518657117719098780321707975172194630353622096067103909898370392198609854379408307789836165618,129097012338404530613682780462171551428566209592344742063532892133360502207665623833531067981523449685179736563,69610099752657686901765121537151861660053299021122866333009071038680162964309598294194050736115668931449084143799072039412,70980021319674951453303596641640477411046281624942012632968799476282827777714014474507232212420593401000056396095221244405,11419359170177415023324205472219245207333806583,2459880046687687939488149890324176158630495399867130885781439330886700791096819319675395466064571149802284977797359042838617087897924096074239]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 123119568400073960467281795464135600267886009789771771209412807212342966644981538692354684226296640380426646313101498164463815892193749429046953018211010451200159269759740761119520057461202415838787816003601166937964851168949180244555415011150810383644343485491945052372139159687525538118964259909050082450813535007510160845668014951702262702436591762682593064430436692390306963448865297127867330456313762297177066334335096268976835302699510991693007028552773744172763803021646524859057808070891059616647975212466145236612362319871769317149296616238925098854290219224990367476608107581117076693370379869478918241740054090535676498045361272331701365057987793344306736531321687932455453761383020130114961939018759420452501055955083818741655860068434405543024849071790158162552674515642341926280203554776417867331464981859215617042034712648789900090301355879609828402991254674777064841689576011074198568491470584720915952691150973986630160947774379527635778368041667986174360787938687397871099627927180742685933800475792352207217070406368421671569784636364821951638391456185563186738957269222644593794844270129541518346458897989286762405184125660976960732563230648073512868317448781980717445794200422066555816412970919074092529911115566448492887574618078009739195414805190200976207576252876425358358703466050357256483416825664136867603385702182890482663889919671968065583079326162451457335910022440095861990669654697871663802229649286381496146657186517628916502508441059743433827898225616782103196395039024212349728129477529699442957746940434737008335886937655902863875929744965571143779748625659820299110847557179658530448295659799289724456308456002955730257361277176093361514866249478066544120976750265829486248667130220948619792856297578436608122071522050717482375601703655311703056610271856261112989764684261724178687890750511318134538250489083836482541264443865293245731888434093641540479584220068449815248308000573713402093485248989661957056593861591817889803696246262002200935904041698600337440945953325623108278032618231879215133944578328540673957914881451288926734884766644162865546797916792508743281940427676719376582725165488087285186572218722647349918508753081163396154435742436347425946291881432652326250986160070708118361970623760523033633518397308310848928490024845291019426077423719057675710899578423046308163164115897898482522889579697157398131227416948090160471827205722991315502609336550741137524571414254408197859954088252006149047097952172915466498029710399673847524780965933147266496851082808085048090726904646947837791496724214457466034370276678860868216646623945239895634587348492605038243948720467441783921407580596678689253819118737668529502614438786323320554201521867568769839502921857686232188660735172712185466344028070961906152668732311432865907253975467723018211257300815847484843602024661261883301309913980248899048204288992608545926745903904330079079223092877130438832686649847364261855843401575967344736453182356742107272672437980202311267821268643658472337407757595469446594742534486590620020364929645314038)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [570911811031785120832593610996785683,25962752089563983969351706162405957,27585315107403574456169878897959505,4605853704487773844603590133244219069150096677669758165983625477427272098299274708647029303328021053714834181,127005341597067236132159495156075389544352616556089222078271236729350429316475023273616697735995462502324478726,127812653109895741304246504111221724147513007432276457033826868000814626168858169926057344266690226743991706375,20185907669662948196797485226015639708694389285583954699,744729421650962622265929883117627630417877456458097159282017386163802841873,69610100987427435220935679432325180228015134534161723247047326261770037963264912749726138827502824152887991272118409077535,35992595757355279197165471778961212500452129,5568290322093331372357287468692287003254495843022938381137912448198777692591740597300796662916296590256335858506240467784,1038482426398829167846217,536106215588545913548920349832356683,4481356459508333922265401890693359706956,3169281252668782003083959247693,751348133529693199572493198198285393290756649229591374,362233209648263652449639572424784388944,93546141300674565282521480219808181465582796645201,1393962083348150193603015755314243567002450,1377628529735974857917716623284116271833939,1017130215942058372774011383716812286953768458707269555872468392410120114560923662590325448740969822692449435362134,126764632968600560471,69017936546041208619382311560024,362234994638950804198923845641690587994,2923826401698247851761364888823406310564700,34401264523347696187571032772092765,1001911597629411057517557823602964677501790,24760694706614433878398211198541995359729279984613524931974233918344513131292926361196713260073038878952775368012656826943683767822295908,39149222196315193482619665715556694414134266360792982089455258500924163609412245663742008730983448415156861219480130902024143836914534,40242806535669791162333527121765224,8533844848983805534306935658,1071090330323869965017975642990251175376753546186029931497152362211163237992459718982187122387448468659625510675307,1071090367073602242185032777872882120500142260266577976601814573038932685264619198329125016517389707775807789835118,8691662554417304413943921114322678564476999062456739398708387342340165434407770085732678088119599940221838182431433588,1071090330341788470469043724730828719177656099071591821953562200678014500343713499986982380820850728162072956347257,40891873363220322565889516012086138,1071090330323869965017975642990251175376753546186029931497152362211894078035901317146481734319176968871362382898049,71879655312726707025409664745074245187415211701546654494260373093826514850943838004695321142768773988305638165508790526856,90919815352679563981824658398711128883441218370509936871213316076479376,1379740535334541744490089183003519389812523887498251335207780361961417528840348132337988129672194485800726634136052240914097799933191043081168800687694748,27475668578666269973764182022982915149072728516168269089791049992875275054089745377398102270879,2532110859325752011862745183572524733073278144261293941546793422619281216836839994595170422853144094741838492790371230627,35988370805602501830605316021668694835962790,64551337650578510377358805017516,35988370805602501830605316021668694835962800,1047492174481275717906099244747076672129427462210769251378868588672021114077343574678543959839484132976841644417977,70971833087706938807600796828243354107592640305666968184001384374736285982732505852901874312419789392471476989548719875002,1020286657173306404632270398720504236802372584849059076560774725750785760755512669581393720992888326828709986280383,4671454717468771147471214629913677645613903787423215901424642476767600486985834521485605866955838365953290077290208329568666887106,8665784696443007611334029852596869733493335881106212591820839131091354404079983787611621332601912424052518048336290762,15808187023360058090932865957133525913931373336398517077518800156030151998596806334540724344242753815815115,2464390502335373828571912067832142566528269647193040,69691375927707477293315879183317,1041729053478947349439449,309096015041242321256321352530086618739783990987816956383522829702406686772143311188641143193775525475621856440591325,1071212344503995058148306287771377866692001584778961902465099432962669710256142077317654280933970226740943376196574,39516462838838555129425053169155875197430527941065463265680870340754661031120991219698252754549168697158068777190783368341271995327456,5659067615511247892751439026839956348950943349662475730543473314309876725564617748912363314553838875819265559551539258340,4762839094584240812177581866155406850989200150540058402488906420170298026477037251415085696149655637634921948843550093526230475751,130762569402250876149985726563378818188502485067269348709844563598888739248538706579620852519318944082485683181,362234426345247027546482342635132527599,11419370053895838861995490939502923023604163572,71879655312726560228059225413785028775415253136358962625962116805883076326676721447362916951921674648884745980064661873656,90195381303095714107065505057322398806740537343148157798818809,536169201977744753697307217272873978,1071090330323869965017975642990251175376753546186029931497152362211163237992461713959995737565751368111262003209214,4824322670922891904751364576625536693965186097038232110482944894738615303366172465774309530580060572147682410058402917542812296191]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3301175879885336144355426415664012596126632153308333520805120626093152890198421886320544609924256145176750283835365990836373507540924724990323101160198004167108292937807205893817506051352496628583079076931874904842323120470089087442751453159991629592046025757346726006587889391803144916286145098356394113701782974825569754602179154417769398235249066897926134857843995530053008346670884707707534178160008292303919675346686768055735610938018401612181884455682298003193761779178793313028261804233045933164911619539700834068863619896812976809227609710086205881184393176150106589679329834357653784740821363835932556259520204965030440659805644711722223834888576694749488434590939674906798249796934047581435159036208312030432843908975140627266756700582399499507436008837298482322027824225704000384010239880975314912860809983964832381176352047208480058391528135785709918858361303878987396184775397031710030838651391729153659603758600554695919238171765951998367353942112439908259905739566647532159743756945725673361022115995682945532066875959069786453542789634874041678548863866292791208716567925948240093597485095704452366615148680852236073276220959062912142267925727378504407573500487339255914294281971505142877744138787339820670980277700242501792280430150739664522827807461822375773994678788203886719893610448458745261046696086519085156768170408150590633650077683291173131370519664899614864211961313677212157846577721306772837482957489387652848627893542992772798538153787472338160267016247049757445929260012749219574881337421380749974832603890199456965282750676494771723371262673853266113315702441874659011092314766289245286082145384890383757122955334155565087077616440361894815881433947825691460775391366552271507551949352133780409564583003771456194421451669773029480605796482084482218548173462352766716866349196704081216115390785125427115738248265389083858425007234035338559589746089642545001770038310070263842503870655554934916484708559127496175115536527275839291352915597911119450316935454042549387775906037835108551834873993788160761293565529871887084493871292876521708988315553774289980449054462631427868172560152040453000280864260553583970160394076444457108886950678139419630672060488047045734190358071602763691883453475261015662927489947640920617658127530783893434827449627137775860433116068130835579916390755845917121961985763735037570572225668597128626080597943846906751134593049387176487144369739922464561950393620307138721257779393129151440492126838884595054258383366775110671446433454871342351885100211334096497495259803340017519880206457265245302424224422507593668181678155051785811158600901719710853528593258327888200115312296920043175596413108686766387341773583609948344547183212764877472695061202821211818758777477141077465746266007879745489731747636450208735971366032912190556609744227844659581178976394984282075486775164579161626062378120854334203646020182036756983055118458971281440839457623345353611145328988558259399860156942090793499440863201054851651829089529025041907914288577966266790535263275311831915592944720)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [71879662700903629101798949002563294257728672871613620277924359025451176876258426486411385296176054295254990204956422808577,1631361387635002802742304345586505555779840617553241090,8359164087264713820669627329937565829348701413563030063633358113621540696509214651383635141718904018096187392200385541,309095563882538087385789280822042753972642032300911192489100848251327481803903557733670817789372863213769320703304710,45036969968687645539515957891807380330949318524861853876899965866550431507662480546473988628508050837018040753173784044872711,45698025937477894138467873199840151370777723207826135096184614661824837298898791892299177838947766121865631965198807403176968,8579824580436797486476334427850283804203860682261949423127163106341526560563271295238003927036531372539657430692373513,45780657933576675213336862613344247750756273793196670248595195761234138022803330810527326490252730532471580866701935322965002,374358228631133698299563680831444448384496545270005896280306642697392118321467830432645287837458866845898503121499606628369015819,368942858134803981776949590628039988026222254107162504531926799766504186079659967887645337825536719232427035912590615277140550668,8415808078533438025145116488323718942615177587812719266397855191789076195028804467676112309701962603334574776988574733,46359081906268142737419788507872922410606127890790416315469263457099243090135103238124367049387481406713223177223830761481230,5578372306821031999324691552714862227878140041827311101434449655924684846615842901372843386863200755470368835303748248591,5497676998130816105897944078589768106805336737610649260991557104526086249188565174248010479973830261354521611303242540048,4626633635499628728261220119727955696988610598850669270224298118307905171719036349860725150250827121776037401708807403918388732947,1020404965059668057807038280415064119943314492631954631079663354722920515357495108477197703050929084193847086523413,2967432401262328458466435182585465026749463,8774371986013142753427623610518793743201196649741280927772259323543394783104723088113253491821575842892948419628868642,297767842768954025997260549959668114467,281816538684263403611402455538459780132,8774371986013142753427256467376137628686365050355957198824672151233849245634230021889760913781527210282299233541399958,40891863462119040783928672781084056,90195601982453598795061108659294308451262978441581752237532569,1393966070301990581850524405572946445510051,1071090330370905152117355179468075468825045874687173213417612644631714358656242794312324473110802135574603848852904,8774417228777813528052437409435350491890521257165062693931110837045981754731886927849740623643678160397318822719235548,177986091370949045448610931445625617947230760799736429482221704053278266403978541031270462201317389294402291204457861915461062440645732865824075654655]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 52546532080026490991455509899011645038347327582293376373625361447919217277318031265090488036727366909908562977027763113460027565542214252513403617978624351790514378904471742144166569494928506740442786897090916171525711536783536347707052841792883986391323490811576422499018209778733286057124580236988391256326215797062996763470641659022172662846236704658607602147002464386673147478798883083925804446712247883368450353248971598940517272771038915659583126567828678277545468206234337789440874740917174725687996187126496052588781184640964386939264798777994474810757020098644815114036386345288584881007868279431706285092346203663205665696077982436367767478419569111652926379918479966455793724458524577414257227800015763872559943132286105529932392142246727918512725740024525892316709335737474158053646690841718907285386685329360997268648535826900867433113865022329415615837768515870101543450851116264284307228236906453689831254023698494557943184729492140091576408222926079056246048897392126132620369358447626373858458885275940658602510430286803957973234387906594544504691354809885091199990771588383124320954031629733152028146421457528166607917425014993444975607593239998073207832860424105143890864061040034504347866405666911923723563397025835393938506012685345509062202558590791148322859244761914764155449965404846113563173898896595272492336675480346561088009542477522273082036862171521375755293978238433845839095442401453911949716445870980915542041208831778055812172677770203156434917575728851662837715641499772829516213997120081089230873346223036393114237232928051534345229764852986982404526874644231007261201758624063246280326323665923872566346710905550613623996512812119298068334610553579867017300173272627959033323636500995334503241100479724847282806704553594215746981759986673278679089978653845234397502610928249108035954967115308487625711314972837812391032319329076579945169865602650789138366880090062698778544780551991232356116162713225748982705782611945496830824023535602922620148394899932441390079688177573994986645112131797108020576210764447591848044872349676661945706978984750445601572078920025080597047926923330959774539963837164741010706743893019874926381901891833149534867892957555523612454965865334284681987211413792110868498018265819663257187469680849415554775965707251559887421592433769913134630578516518691081359160342456198904907308669179116009336185195164039674444304946396402591786851173864019647364700274788243876016817803573629941282173671285623161158521395144582429396365918221965015515842370777059169019854973861861551154235905583171935089764982019860972413615753662054931233849050675376283864520489916573842946493647344576146986671713549350067995430882393633670404726154598687956259822390703712153669457997618832908179026455349243398979777043117965196501346669874238482368668025820680317975032624491087769213557971762455445282439031784413564582919486724635827689272576952238717423284969686403928110449571342744362458997067128)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8497326629963096545625625187640608112799474978164412394166146367026387080604199010520355307065366080416718553337669151,69610103450203569577107657405229218241498930582239131817593107929619627401532065694129047834564760635644924555759324341800,45615393941379113063610083877112029952285137747396550469944383826641147489503284564589755904861530147939989461079952717882926,8497326630330056324184036629498339456047808888691862792433071346824406775626465975928190837787080850047412543831516724,570248499278146184449110601362274698981892663358375171334653656470655026844171601990261381071050586771452097838602618738419268,2967419103708201272163370914368746516751941,1393950781015517679604295926526328203159112,93547479535968531620731754838656181512978377909841,36348613544293942338457014503908950,297767599320549960002950986585595094615,69691372300930018442830211557040,2532120709827301110482548253332549768794567150271258631047093354350421166690065250930769445867667191885011000107951302321,8589247504806682855256204978,2542211320508136983410133636631545447310002695376602742443540544933639380509295563416910654184621680182538836556545894068,69691377136633296910143003403957,69691375925493147428529279968950,2562386379444690082239589985800428718261616050636145668338628270325597287868627183980176519285151029099866238813430982327,68034393827318213474922277212643210247267090222879403965793024071612395898163104110858663413755684116709639007361709483704,4605853704487773787564096118973326404689458886391266411542726485503837026766025772354633154752008202232112947,570911791224741243513593725497485109,2268217122389852068817575112734200808740995185947812844219855870104276242108820983011871200558349955624850661531994571361349223425853,2562386379444304769986871868637602381649687639881064302573135859765624790828479552514611961016084351194757368278511888190,309094812348911599758956087032776987970148783767966309138108459516140830857528712820059255799357067330262724975372096,5578374773054000915233326828831863558397116836506046417369886975542052576877645464762794935969638383872160866320940902212,265859879558094800544812337309084133308,4605889540951162278079521156055369140367311240992417189447316349036321555049796595248384546594328689420380130,297767761579826788330816608434633746403,37731300335560498017450694217868284664324802706050574845960496325619825415903864532104130135775441229486242244581,1037271317134167058792190574663160170019467160420460497334734663943650766675316595302843988626443916385511842883558,993231446619751845846983582245491074245194918324621311143464251922927444391860219377621501244658246343462305769447,130748331338363032839108354857208395431732610618411856872210981715229887450251430480386968014671187622781626344,55662153714352361053080376577892770410608817557340826568421741748426647537,5890266683863539747015265316962782374767612608090632495936645299005806075994317529055157983355945246747895794,6257226462421951188872996660211116285295063006357557475734659513307713736168475098346360951853565356596635635,671103149185890637927195395936452345500079409328826915208064845419414232772885235505915123097577253012671867257989110,993532060070346896500177882680273028502697600455838757811601532728164478276572076950402201205199666764384552724477,4393111670605774152933233861057910515711]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 40403117009516689305541143440412349711571300565614235156355781961615303577930805651163431458174881721448414894046181969982256839855002037814470916014452862886124244333554852835261730605487540444283048474226957438346859348110767485509154724052789430211954257528982925843545881739820758730705713724663945614927852894128291014583096540945952618244062220495067306378151360185844644152936317242537207895948028596368239888446274221354382244272101117235302042157760695282336742955319732935937571103237201040472812057123331314683710212639062294695486497072450991737791964445994598814433213357383157404938714318171656503126604359992787305966604334262113232525713567906486282690774147651682446746588565191891467482789545539701928227506270191240618747927274403694971083386809312783916315868784430232400109989783368329146223909139880400641313219904565370868049018477776511662932779030498553757842740547750847150429705098990332655452980754782108522550196248640448040153021769496005089042279657035458970784867967489800080633318814691504290023283360953440383933206067182827419063242290838588322692514143047894480827926509813449974279502745882031347911480672118758698827025523590579676761016270719650126945574821677551420356608154244156687612237814686628729945659212639356116469428928255111788667410453806939970088784520587121740155284426142241391703221124973985636446756079576817277537856460730103859390773952045890014547584882357270768159416015629021347384641752236153700118581887373492442635259195352857213624774791319058933980591891695042879686641398569395314206635645593577983190230480812507309369825281171166094060573988157290103203589861761466582122990783435234595005398134042265619012621642622225427876484859170993099446475563531056361666826991178817945390035820682411815898353798743830436809876870333585536684253561486432408120119945313625035450040992377367846573187495620378773080858409569603778917779572852523248983825810762100965084308842935673123538698362278768442821318127280641463295561818975591695414076230348082671732684595414535057554356125030635457290827812944278899072102722539027513126323631132647900973845758079278701126031095036597784140856708505630569892004541856256954145823769859326993323124070034293451330948891148006729563448859836830144319885049241827301786087658565275318546169119506263031483469450546905524464443881556008338454805007738512750721282864682397167911808866379709700402868226747117626999473283771483402635559226938953866979424258994407331855329108216084855841105429960375969744591187780035116156151784219430395597296578535316830511771099078307761599596543245170205393774760080500253747707676119262470478950512566823094570668294457688614923513275667847054822166428115671078825736665118792450044247924688775522080177748157454992305505131571257461153823584658975715707251512958996758801891674890175910705804773781018828147926037738386656460489371792286183969379084642061171338842661862041943443890878762447223688676)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [671103149185890637926995126780977552085436730486655746698281934573537758158354467260538204007755167467500884702898187,680953650734989257730064886806013455536706665304272108365269007924599188601228769913391770571476396377702541700475062,123702703590041533155439913066840384349605562971686897260089108800633260374907605149995871019516881513685821691,309096766336340467588201691080633516698555560335847000860240814410463985833164885057865218881208525629034022737914201,37731153547163842867725075406629526960684603138499789986073218149377945969662376132109663146633980793211934845370,1017130215942058372773986936798419367835769863942312374147781644849239203431426475953072643102806794809286808676797,309093609858366204053446782967875195204675781595847193981666369192843813733712862807754229746627806135250332481071550,2582558971696766955856691575820742982928870855266857082434331357465730273446440693471254800783214194145406201899606190562,2532101008824202913243762499712355575168859271105827908189380881390984325131713186147475247253375674122861600833619995124,307399317933989197265860977200136589895950431281365300234201969307614318955739407282185466856746320456981797755463882535219914776460241407]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 106271118192746475194328583013857781320771400113856962511564378210103533863804564233474193856105145232164135624991097514342417987908584726593526171085619405434243350266125470112942892470218581187448816693268694002014425855186369755100578202695066325437677898855109779294142286887356440890784748587194839804588090593250577052198480471081280984811711102869900751980271241836352207080555448222953748318646805607984703346397263558135375585497136791221271121996966685153750177443432317311721719960077179545011011088466561702726611510324271408250479351031994007210912661147447348135955262646488462277215585177001172283771625259800572539361159674862148492277425141108540495422295098581843297063836166606965029742535182088585991593123416731728042345756688544551205121527401694424383480448988043651852571328266475613746689645009230729460249342069326737186141727530704250035806571307831080410803265582523563503824398372356314446156228611013171463079009074925998034389355354273558687051459209871947273786309879849396005767820405937824372940799665936625722817990785578135252438355681509116378841596260563952954201546708069096465912243971250751711397435165037933073482701661186872249379353265568859026668473113767660561471385811062532379059606995979826326933228093206833750935461032599706021651197859516910295373389863426653458358759673976640166200810215327715566935166700233684446938212134565183935916908081112384433540449711133447856739786460838082750627255431885934515402991974141166635735947011680306569771893926770598366255594795062135881375761353591033815736080174887158062375032668970932360079397582799761599279570489224233268784955366195037905353580610960554647641740473471234273405283724216320273730144162283485719797044305659312849026298419745670912292890722015768411768477176200210465421676343538645508922224012192903173158086674754409757130703785798309298637790332301591795488894268274403394434521834939954381047481498002423806170403638810648928708141038113446283289905096540833628350590417212903640076059035518217400396032544948768921235885287764886166316801419529714639618656076878536894689648359287473419992506232101891941856920758588478675123508122399836217545432542071219196321500452103751283029889104514216564662298950284872756948128765795336810856633529118415214342659517925333189816779003277681582452473627490262023496485204161369922540683041507400314569829282553011448008368063492029596615008544376528928141763920351896884346290001076422841025305067460869871626667392291190405209781884486742506331160784329337898262387333653806772962354513264514912786907286028749866250758026531563939409235750849048990619192177323393238656457697625039779031946638574440730152519368518573562449216595964099633694894784258085358978898578336292718977880185994979554636953574855592530786243530551801827738855789496308265750354760396365089289919083283025333083283801463249366015314811089886088332061017266704487804605513549984045991720374400261556935590205648995555612752876094835868575251217821105087740571196631737432802064746629580945200215259790082084050589429730062092966960707431682195097099737157527732070956682841)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [562238001036105198677257827023110802033715906486570178517159460188130199088541931350338969142483675621914]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 27 s13 10752 (Replay.Compact.unpack 27 10752 374141847287601527516821952698862093757527377676803241403403456509585376692193082909315077860199034418566778177665772957955040059649658614696731255789)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265623489504920008714795174617371022978479820821833839438001603208 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 10778
  rw [show get s14 10778 = 3618503058265623489504920008714795174617371022978479820821833839438001603208 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265623489504920008714795174617371022978479820821833839438001603208)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b36 : f 36 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b52 : f 52 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b70 : f 70 = false)
    (b72 : f 72 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b88 : f 88 = false)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265623489504920008714795174617371022978479820821833839438001603208 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265623489504920008714795174617371022978479820821833839438001603208 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=45 ∨ z.val=53 ∨ z.val=73 ∨ z.val=99 ∨ z.val=103 ∨ z.val=105 ∨ z.val=123 ∨ z.val=131 ∨ z.val=140 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=175 ∨ z.val=176 ∨ z.val=181 ∨ z.val=204 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b22,b26,b36,b49,b51,b52,b61,b65,b70,b72,b76,b77,b80,b86,b87,b88,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have b36 : plus l z d 36 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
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
  have b52 : plus l z d 52 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 52 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 51 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
  have b70 : plus l z d 70 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 5 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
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
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b22 b26 b36 b49 b51 b52 b61 b65 b70 b72 b76 b77 b80 b86 b87 b88 b90 b102 b112 b113 b125
