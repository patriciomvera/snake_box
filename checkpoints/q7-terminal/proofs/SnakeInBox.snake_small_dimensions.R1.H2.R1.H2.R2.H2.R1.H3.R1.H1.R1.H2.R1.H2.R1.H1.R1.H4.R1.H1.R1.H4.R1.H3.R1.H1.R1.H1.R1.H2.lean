import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 4522433) (leaf 39729766433))) (.fork (leaf 138003676356763) (.fork (leaf 66526426882121) (leaf 4407807)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 4473287))) (.fork (.fork (leaf 16084282273381965851) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 44562194537))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 57842559))) (.fork (leaf 72022508068867) (.fork (leaf 130303738880045) (leaf 62129454243881)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 53418339))) (.fork (.fork (leaf 68727329300533) (leaf 97318524526761)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 5 (by decide)),⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 4 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 105014166282395))) (.fork (leaf 141304358904001) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 44532435656713))) (.fork (.fork (leaf 689) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 131403519221807))))) :=
  ⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588029) (.fork (leaf 96211495673895) (leaf 66528037642281))) (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 4407735)))) (.fork (.fork (leaf 43219853397) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))) (.fork (.fork (leaf 138005018599635) (leaf 472101184289)) (.fork (leaf 38118957065) (leaf 4473219))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 125909316427875)))) (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 139105066770555) (leaf 124807926014083)) (.fork (leaf 57731273482311) (leaf 452503003883))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 22 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 601) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))) (.fork (leaf 467537224469) (.fork (leaf 70926621089857) (leaf 85218258280467)))) (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985)) (.fork (leaf 140204444672183) (leaf 4506029))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4538837) (leaf 69827243663423))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 42817151055)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 123710025097375) (leaf 53598585))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 67626072629275))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 102815008776219) (leaf 28039358603267))) (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 58384681) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 51809779796) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 435992208065))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912723574861) (.fork (leaf 122606218076303) (leaf 57285435))) (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 62125695672337)))) (.fork (.fork (leaf 4456857) (.fork (leaf 56367819) (leaf 106115691307167))) (.fork (.fork (leaf 124801751244899) (leaf 54352341)) (.fork (leaf 4587983) (leaf 62127843418129))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 70927023808577))) (.fork (leaf 15976165094388424707) (.fork (leaf 106115288719541) (leaf 43756789853)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 4571523) (leaf 4538779))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 55530505183301) (leaf 129207851573347))))) :=
  ⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 4424185) (leaf 58384741))) (.fork (.fork (leaf 139105067229307) (leaf 4571585)) (.fork (leaf 49796268086) (leaf 55220799)))) (.fork (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 112706183635021))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 70926889525313)) (.fork (leaf 15940131898786537499) (leaf 44964896879))))) :=
  ⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (.fork (leaf 4440533) (leaf 66527500754985))) (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 31339772813353)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 53565813) (leaf 4424177))) (.fork (.fork (leaf 57465681) (leaf 132503030849709)) (.fork (leaf 67626206978075) (leaf 123709622493337))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 16 6 (by decide)),⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (leaf 130307497500845) (.fork (leaf 56548065) (leaf 7194383321030331514884)))) (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4489697) (leaf 54663675))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 453979579121) (.fork (leaf 42334217707533) (leaf 623))) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 53205321) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 62125695672361) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 70927023349823)) (.fork (leaf 44535388905489) (leaf 58203051))))) :=
  ⟨⟨⟨(incC true 15 31 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 457201197817) (leaf 647))) (.fork (.fork (leaf 53795217) (leaf 55528894341157)) (.fork (leaf 4587981) (leaf 136905641205941)))) (.fork (.fork (leaf 57662313) (.fork (leaf 68725718556701) (leaf 575))) (.fork (.fork (leaf 4530727) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48051224604) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (leaf 58384725) (.fork (leaf 140204578660475) (leaf 95115071037453)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 14844279480323) (leaf 4972718)) (.fork (leaf 53008689) (leaf 911196409186092210184164016208))))) :=
  ⟨⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 41 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57105189) (.fork (leaf 141304358969569) (leaf 35737416622125))) (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573)))) (.fork (.fork (leaf 45636067449) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 136905775308983) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 53823291506))))) :=
  ⟨⟨⟨(monoC true 24 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 641) (.fork (leaf 123709890896077) (leaf 69827109511271))) (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 22541129293829)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 16228415060087103611) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 448207512287))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901619) (.fork (leaf 58384693) (leaf 72020360519683))) (.fork (.fork (leaf 4588027) (leaf 70927023825015)) (.fork (leaf 52212482138) (leaf 95117218521101)))) (.fork (.fork (leaf 631) (.fork (leaf 437334549187) (leaf 121509793800269))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4506031) (leaf 123709622509721))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 105015642808479))) (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)))) (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 62127843385361) (leaf 58399683))) (.fork (.fork (leaf 140204578824383) (leaf 85214097530891)) (.fork (leaf 136901614297269) (leaf 655))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53959077) (.fork (leaf 56628540153895) (leaf 473577759523))) (.fork (leaf 583) (.fork (leaf 101716972740661) (leaf 1223161534422098876556561989742)))) (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 133605897822307))) (.fork (.fork (leaf 55073325) (leaf 4497955)) (.fork (leaf 58384761) (leaf 140204713140347))))) :=
  ⟨⟨⟨(monoC true 7 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555201) (.fork (leaf 55530505150469) (leaf 57729259741193))) (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771)))) (.fork (.fork (leaf 4432411) (.fork (leaf 85214231748619) (leaf 4506055))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 665) (leaf 35738356211759))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141302345244833) (.fork (leaf 473846227747) (leaf 72022508199939))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 123710025162959) (leaf 437603017411))) (.fork (.fork (leaf 121509793341517) (leaf 68727329169461)) (.fork (leaf 57449295) (leaf 106114751783085))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 132507057627309) (leaf 56531679))) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 792339658304644129070137081888) (leaf 4424161)))) (.fork (.fork (leaf 4489615) (.fork (leaf 54532587) (leaf 72019286728707))) (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 55401045) (leaf 615))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 434515632827) (.fork (leaf 35736342732817) (leaf 114912724033613))) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 141304358772929) (leaf 35737416605737)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 54303183))))) :=
  ⟨⟨⟨(incC true 2 4 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 58186665) (leaf 62129453998121))) (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 645)))) (.fork (.fork (leaf 53778831) (.fork (leaf 29140078370853) (leaf 4506061))) (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 68725718556749) (leaf 569))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 70926889607285))) (.fork (.fork (leaf 124808194449539) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 139103322218701))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 37 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52822711) (.fork (leaf 35736342749201) (leaf 121509793849421))) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 66526426865737)))) (.fork (.fork (leaf 123710025179351) (.fork (leaf 16408510665058967587) (leaf 1208304440598833875861399470184))) (.fork (.fork (leaf 56171187) (leaf 45501833335)) (.fork (leaf 443509318355) (leaf 136905775440087))))) :=
  ⟨⟨⟨(incC true 1 2 1 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58006419) (.fork (leaf 107211175518211) (leaf 4555181))) (.fork (leaf 4440573) (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 639) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 136904298930377)) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139))))) :=
  ⟨⟨⟨(monoC true 29 9 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (leaf 4588001) (.fork (leaf 448073278175) (leaf 58384685)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 4522491) (leaf 51944013910))) (.fork (.fork (leaf 454248047345) (leaf 436126442177)) (.fork (leaf 822024830477183337389646970892) (leaf 122608365592731))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),⟨(incC true 11 22 5 (by decide +kernel)),(endC h 21 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 7 (by decide +kernel)),(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 141304224555201) (leaf 16228362279233740827))) (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 985462536780692576485103419406) (leaf 57727112241161))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 58383297)) (.fork (leaf 85214231765019) (leaf 15971660945005240323))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 653))) (.fork (leaf 4456927) (.fork (leaf 53942691) (leaf 56628003282983)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 4596271) (leaf 4571547))) (.fork (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)) (.fork (leaf 42336097181701) (leaf 129207851311203))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),⟨(monoC true 18 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 95111044505643) (leaf 137996964552795))) (.fork (leaf 4456953) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (.fork (leaf 4555235) (leaf 452368769771)) (.fork (leaf 599) (leaf 123709890928845))))) :=
  ⟨⟨⟨(monoC true 13 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 112707257376845) (leaf 85218258313243))) (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 136901614280857)))) (.fork (.fork (leaf 671) (.fork (leaf 54122937) (leaf 140204444672231))) (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 118211393167559) (leaf 57731273269289))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 123710025162911))) (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 106113677910169)))) (.fork (.fork (leaf 470758843163) (.fork (leaf 106114751766697) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (leaf 14844816416771))))) :=
  ⟨⟨⟨(incC true 16 32 6 (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909315919971) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552))) (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 58384669)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 24740957888517) (leaf 41877512257)) (.fork (leaf 435857973953) (leaf 122606218076311))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(endC h 13 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (leaf 35737416605713) (.fork (leaf 123709622067353) (leaf 56351433)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 5218911) (leaf 54335955))) (.fork (.fork (leaf 4506063) (leaf 476799378221)) (.fork (leaf 141304358985919) (leaf 70927023808625))))) :=
  ⟨⟨⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835915977) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (leaf 440690401997) (.fork (leaf 472369652513) (leaf 40134926016521)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 4538755) (leaf 132507191861423))) (.fork (.fork (leaf 4489627) (leaf 1109271653573446052925511303232)) (.fork (leaf 48185458718) (leaf 127008828055651))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 6 13 5 (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55024167) (.fork (leaf 58384727) (leaf 4571563))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 61029808365607)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 14844413698051))) (.fork (.fork (leaf 88521357615255) (leaf 467805692693)) (.fork (leaf 141304358969537) (leaf 26941189365777))))) :=
  ⟨⟨⟨(monoC true 13 3 (by decide)),⟨(endC h 42 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208))) (.fork (leaf 460288582399) (.fork (leaf 681) (leaf 124805778268291)))) (.fork (.fork (leaf 475322802985) (.fork (leaf 4522493) (leaf 55777923))) (.fork (.fork (leaf 66524279119913) (leaf 69827109511255)) (.fork (leaf 138005152948451) (leaf 40133315338245))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 19 38 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289))) (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 72022508003331) (leaf 1158778375661147563935220793428)) (.fork (leaf 70927023825007) (leaf 66528037642343))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 53401953) (leaf 66528306044981))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 141303956119745) (leaf 62129856897103)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133))))) :=
  ⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 54483429) (leaf 57728185999369))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 478410187567)) (.fork (leaf 140204578693311) (leaf 70926889590897)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 442032743119)) (.fork (leaf 57826173) (leaf 134702322573365))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 7 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322065461) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954))) (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489)))) (.fork (.fork (leaf 58384765) (.fork (leaf 437737251523) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 470624609051) (leaf 136904298930389)) (.fork (leaf 62129856700463) (leaf 139104127590573))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 13 26 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 61 true (by decide)),⟨(incC true 4 8 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 463107498759) (.fork (leaf 734096635537178628) (leaf 4456929))) (.fork (leaf 4505999) (.fork (leaf 58384657) (leaf 72020360470531)))) (.fork (.fork (leaf 138004481400955) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 24740957921293) (leaf 41743278143)) (.fork (leaf 53188935) (leaf 57252663))))) :=
  ⟨⟨⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel)),⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 141304224751857) (leaf 26941055115281))) (.fork (leaf 120406925860891) (.fork (leaf 16512123694669062235) (leaf 4456937)))) (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 5014111))) (.fork (.fork (leaf 54319569) (leaf 62127843418185)) (.fork (leaf 125906229502117) (leaf 476665144109))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54628696190) (.fork (leaf 4456855) (leaf 55810695))) (.fork (.fork (leaf 4473271) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 4538829)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837))) (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 4505987) (leaf 4407707))))) :=
  ⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 4506027) (leaf 140204578791547)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 4972590)) (.fork (leaf 432904823479) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467671458581) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (leaf 26941189365801) (.fork (leaf 85218258280459) (leaf 16404006515675783203)))) (.fork (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 136905775440055) (leaf 4571565))))) :=
  ⟨⟨⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 66527500738633) (leaf 53689057392))) (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 42951385169) (.fork (leaf 66524816023605) (leaf 53614971))) (.fork (.fork (leaf 4555249) (leaf 123708011454623)) (.fork (leaf 132504104607917) (leaf 123709622395033))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (.fork (leaf 56695539) (leaf 4456895)) (.fork (leaf 127008962797667) (leaf 54712833)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 58384687))) (.fork (.fork (leaf 72019286777859) (leaf 4555259)) (.fork (leaf 100615985504407) (leaf 42280214599))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53385567) (.fork (leaf 141303956250849) (leaf 16223858129850556443))) (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 140200686117023)))) (.fork (.fork (leaf 124801482776643) (.fork (leaf 1188499817268455151218130681952) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 123709085573325) (leaf 931005867666333557035696324664)) (.fork (leaf 478275953455) (leaf 140204578824415))))) :=
  ⟨⟨⟨(monoC true 4 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023743041) (.fork (leaf 85214097530899) (leaf 132506789388489))) (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967)))) (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 451026428647))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 8 (by decide)),⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 58384753) (leaf 139105067032699))) (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (leaf 4588003) (.fork (leaf 55237185) (leaf 40266702889))) (.fork (.fork (leaf 139103322218709) (leaf 52642485)) (.fork (leaf 911196409186092210183895384112) (leaf 57072417))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 14 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131403384938543) (.fork (leaf 4522495) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 35738356146207)) (.fork (leaf 1143928535577249675704961974350) (leaf 62127843434573)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 55630449) (leaf 66524279136309))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140202833862863) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (leaf 123705863954585) (.fork (leaf 119311307448473) (leaf 14844950634499)))) (.fork (.fork (leaf 127008827564131) (.fork (leaf 46574649350) (leaf 4538849))) (.fork (.fork (leaf 447939044063) (leaf 123709085556937)) (.fork (leaf 4440571) (leaf 4555237))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 11 22 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 454113813233) (.fork (leaf 42334217674757) (leaf 625))) (.fork (leaf 53221707) (.fork (leaf 130306155323469) (leaf 105014032031887)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 4424089))) (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 2163392811492445440261135065858036871672676356) (leaf 58219437))))) :=
  ⟨⟨⟨(incC true 15 31 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 3 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 96211495673871) (leaf 457335431929))) (.fork (leaf 4571575) (.fork (leaf 649) (leaf 30239724216359)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 123708011454617) (leaf 4563499))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 23641312026627)))) (.fork (.fork (leaf 53025075) (.fork (leaf 88521357615247) (leaf 141304358904033))) (.fork (.fork (leaf 62125695688749) (leaf 1010224360840251973481320742936)) (.fork (leaf 106115557138605) (leaf 46173003905))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 2 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443777786579) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (leaf 4555261) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 4506057))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(incC true 8 16 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 58384705))) (.fork (leaf 72020360585219) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4571567))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 56515293)))) (.fork (.fork (leaf 140200551833759) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 747768376060022817247728025614))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 106115288703129) (leaf 657))) (.fork (.fork (leaf 33538661785629) (leaf 53975463)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 4522433) (leaf 39729766433))) (.fork (leaf 138003676356763) (.fork (leaf 66526426882121) (leaf 4407807)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 4473287))) (.fork (.fork (leaf 16084282273381965851) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 44562194537))))) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 57842559))) (.fork (leaf 72022508068867) (.fork (leaf 130303738880045) (leaf 62129454243881)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 53418339))) (.fork (.fork (leaf 68727329300533) (leaf 97318524526761)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 105014166282395))) (.fork (leaf 141304358904001) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 44532435656713))) (.fork (.fork (leaf 689) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 131403519221807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588029) (.fork (leaf 96211495673895) (leaf 66528037642281))) (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 4407735)))) (.fork (.fork (leaf 43219853397) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))) (.fork (.fork (leaf 138005018599635) (leaf 472101184289)) (.fork (leaf 38118957065) (leaf 4473219))))) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 125909316427875)))) (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 139105066770555) (leaf 124807926014083)) (.fork (leaf 57731273482311) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (leaf 601) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))) (.fork (leaf 467537224469) (.fork (leaf 70926621089857) (leaf 85218258280467)))) (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985)) (.fork (leaf 140204444672183) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4538837) (leaf 69827243663423))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 42817151055)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 123710025097375) (leaf 53598585))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 102815008776219) (leaf 28039358603267))) (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 58384681) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 51809779796) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 435992208065))))) (.fork (.fork (.fork (leaf 114912723574861) (.fork (leaf 122606218076303) (leaf 57285435))) (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 62125695672337)))) (.fork (.fork (leaf 4456857) (.fork (leaf 56367819) (leaf 106115691307167))) (.fork (.fork (leaf 124801751244899) (leaf 54352341)) (.fork (leaf 4587983) (leaf 62127843418129)))))) (.fork (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 70927023808577))) (.fork (leaf 15976165094388424707) (.fork (leaf 106115288719541) (leaf 43756789853)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 4571523) (leaf 4538779))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 55530505183301) (leaf 129207851573347))))) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 4424185) (leaf 58384741))) (.fork (.fork (leaf 139105067229307) (leaf 4571585)) (.fork (leaf 49796268086) (leaf 55220799)))) (.fork (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 112706183635021))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 70926889525313)) (.fork (leaf 15940131898786537499) (leaf 44964896879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (.fork (leaf 4440533) (leaf 66527500754985))) (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 31339772813353)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 53565813) (leaf 4424177))) (.fork (.fork (leaf 57465681) (leaf 132503030849709)) (.fork (leaf 67626206978075) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (leaf 130307497500845) (.fork (leaf 56548065) (leaf 7194383321030331514884)))) (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4489697) (leaf 54663675))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454)))))) (.fork (.fork (.fork (.fork (leaf 453979579121) (.fork (leaf 42334217707533) (leaf 623))) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 53205321) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 62125695672361) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 70927023349823)) (.fork (leaf 44535388905489) (leaf 58203051))))) (.fork (.fork (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 457201197817) (leaf 647))) (.fork (.fork (leaf 53795217) (leaf 55528894341157)) (.fork (leaf 4587981) (leaf 136905641205941)))) (.fork (.fork (leaf 57662313) (.fork (leaf 68725718556701) (leaf 575))) (.fork (.fork (leaf 4530727) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48051224604) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (leaf 58384725) (.fork (leaf 140204578660475) (leaf 95115071037453)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 14844279480323) (leaf 4972718)) (.fork (leaf 53008689) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 57105189) (.fork (leaf 141304358969569) (leaf 35737416622125))) (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573)))) (.fork (.fork (leaf 45636067449) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 136905775308983) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 53823291506)))))) (.fork (.fork (.fork (.fork (leaf 641) (.fork (leaf 123709890896077) (leaf 69827109511271))) (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 22541129293829)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 16228415060087103611) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 448207512287))))) (.fork (.fork (.fork (leaf 137997098901619) (.fork (leaf 58384693) (leaf 72020360519683))) (.fork (.fork (leaf 4588027) (leaf 70927023825015)) (.fork (leaf 52212482138) (leaf 95117218521101)))) (.fork (.fork (leaf 631) (.fork (leaf 437334549187) (leaf 121509793800269))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4506031) (leaf 123709622509721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 105015642808479))) (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)))) (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 62127843385361) (leaf 58399683))) (.fork (.fork (leaf 140204578824383) (leaf 85214097530891)) (.fork (leaf 136901614297269) (leaf 655))))) (.fork (.fork (.fork (leaf 53959077) (.fork (leaf 56628540153895) (leaf 473577759523))) (.fork (leaf 583) (.fork (leaf 101716972740661) (leaf 1223161534422098876556561989742)))) (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 133605897822307))) (.fork (.fork (leaf 55073325) (leaf 4497955)) (.fork (leaf 58384761) (leaf 140204713140347)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (.fork (leaf 55530505150469) (leaf 57729259741193))) (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771)))) (.fork (.fork (leaf 4432411) (.fork (leaf 85214231748619) (leaf 4506055))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 665) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 141302345244833) (.fork (leaf 473846227747) (leaf 72022508199939))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 123710025162959) (leaf 437603017411))) (.fork (.fork (leaf 121509793341517) (leaf 68727329169461)) (.fork (leaf 57449295) (leaf 106114751783085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 132507057627309) (leaf 56531679))) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 792339658304644129070137081888) (leaf 4424161)))) (.fork (.fork (leaf 4489615) (.fork (leaf 54532587) (leaf 72019286728707))) (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 55401045) (leaf 615))))) (.fork (.fork (.fork (leaf 434515632827) (.fork (leaf 35736342732817) (leaf 114912724033613))) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 141304358772929) (leaf 35737416605737)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 54303183)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 58186665) (leaf 62129453998121))) (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 645)))) (.fork (.fork (leaf 53778831) (.fork (leaf 29140078370853) (leaf 4506061))) (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 68725718556749) (leaf 569))))) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 70926889607285))) (.fork (.fork (leaf 124808194449539) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 139103322218701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52822711) (.fork (leaf 35736342749201) (leaf 121509793849421))) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 66526426865737)))) (.fork (.fork (leaf 123710025179351) (.fork (leaf 16408510665058967587) (leaf 1208304440598833875861399470184))) (.fork (.fork (leaf 56171187) (leaf 45501833335)) (.fork (leaf 443509318355) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 58006419) (.fork (leaf 107211175518211) (leaf 4555181))) (.fork (leaf 4440573) (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 639) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 136904298930377)) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139)))))) (.fork (.fork (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (leaf 4588001) (.fork (leaf 448073278175) (leaf 58384685)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 4522491) (leaf 51944013910))) (.fork (.fork (leaf 454248047345) (leaf 436126442177)) (.fork (leaf 822024830477183337389646970892) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 141304224555201) (leaf 16228362279233740827))) (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 985462536780692576485103419406) (leaf 57727112241161))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 58383297)) (.fork (leaf 85214231765019) (leaf 15971660945005240323)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 653))) (.fork (leaf 4456927) (.fork (leaf 53942691) (leaf 56628003282983)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 4596271) (leaf 4571547))) (.fork (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)) (.fork (leaf 42336097181701) (leaf 129207851311203))))) (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 95111044505643) (leaf 137996964552795))) (.fork (leaf 4456953) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (.fork (leaf 4555235) (leaf 452368769771)) (.fork (leaf 599) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 112707257376845) (leaf 85218258313243))) (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 136901614280857)))) (.fork (.fork (leaf 671) (.fork (leaf 54122937) (leaf 140204444672231))) (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 118211393167559) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 123710025162911))) (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 106113677910169)))) (.fork (.fork (leaf 470758843163) (.fork (leaf 106114751766697) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (leaf 14844816416771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125909315919971) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552))) (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 58384669)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 24740957888517) (leaf 41877512257)) (.fork (leaf 435857973953) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (leaf 35737416605713) (.fork (leaf 123709622067353) (leaf 56351433)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 5218911) (leaf 54335955))) (.fork (.fork (leaf 4506063) (leaf 476799378221)) (.fork (leaf 141304358985919) (leaf 70927023808625)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (leaf 440690401997) (.fork (leaf 472369652513) (leaf 40134926016521)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 4538755) (leaf 132507191861423))) (.fork (.fork (leaf 4489627) (leaf 1109271653573446052925511303232)) (.fork (leaf 48185458718) (leaf 127008828055651))))) (.fork (.fork (.fork (leaf 55024167) (.fork (leaf 58384727) (leaf 4571563))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 61029808365607)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 14844413698051))) (.fork (.fork (leaf 88521357615255) (leaf 467805692693)) (.fork (leaf 141304358969537) (leaf 26941189365777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208))) (.fork (leaf 460288582399) (.fork (leaf 681) (leaf 124805778268291)))) (.fork (.fork (leaf 475322802985) (.fork (leaf 4522493) (leaf 55777923))) (.fork (.fork (leaf 66524279119913) (leaf 69827109511255)) (.fork (leaf 138005152948451) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289))) (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 72022508003331) (leaf 1158778375661147563935220793428)) (.fork (leaf 70927023825007) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 53401953) (leaf 66528306044981))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 141303956119745) (leaf 62129856897103)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133))))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 54483429) (leaf 57728185999369))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 478410187567)) (.fork (leaf 140204578693311) (leaf 70926889590897)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 442032743119)) (.fork (leaf 57826173) (leaf 134702322573365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322065461) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954))) (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489)))) (.fork (.fork (leaf 58384765) (.fork (leaf 437737251523) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 470624609051) (leaf 136904298930389)) (.fork (leaf 62129856700463) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 463107498759) (.fork (leaf 734096635537178628) (leaf 4456929))) (.fork (leaf 4505999) (.fork (leaf 58384657) (leaf 72020360470531)))) (.fork (.fork (leaf 138004481400955) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 24740957921293) (leaf 41743278143)) (.fork (leaf 53188935) (leaf 57252663)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 141304224751857) (leaf 26941055115281))) (.fork (leaf 120406925860891) (.fork (leaf 16512123694669062235) (leaf 4456937)))) (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 5014111))) (.fork (.fork (leaf 54319569) (leaf 62127843418185)) (.fork (leaf 125906229502117) (leaf 476665144109))))) (.fork (.fork (.fork (leaf 54628696190) (.fork (leaf 4456855) (leaf 55810695))) (.fork (.fork (leaf 4473271) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 4538829)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837))) (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 4505987) (leaf 4407707))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 4506027) (leaf 140204578791547)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 4972590)) (.fork (leaf 432904823479) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 467671458581) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (leaf 26941189365801) (.fork (leaf 85218258280459) (leaf 16404006515675783203)))) (.fork (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 136905775440055) (leaf 4571565)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 66527500738633) (leaf 53689057392))) (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 42951385169) (.fork (leaf 66524816023605) (leaf 53614971))) (.fork (.fork (leaf 4555249) (leaf 123708011454623)) (.fork (leaf 132504104607917) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (.fork (leaf 56695539) (leaf 4456895)) (.fork (leaf 127008962797667) (leaf 54712833)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 58384687))) (.fork (.fork (leaf 72019286777859) (leaf 4555259)) (.fork (leaf 100615985504407) (leaf 42280214599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53385567) (.fork (leaf 141303956250849) (leaf 16223858129850556443))) (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 140200686117023)))) (.fork (.fork (leaf 124801482776643) (.fork (leaf 1188499817268455151218130681952) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 123709085573325) (leaf 931005867666333557035696324664)) (.fork (leaf 478275953455) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 70927023743041) (.fork (leaf 85214097530899) (leaf 132506789388489))) (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967)))) (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 451026428647)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 58384753) (leaf 139105067032699))) (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (leaf 4588003) (.fork (leaf 55237185) (leaf 40266702889))) (.fork (.fork (leaf 139103322218709) (leaf 52642485)) (.fork (leaf 911196409186092210183895384112) (leaf 57072417))))) (.fork (.fork (.fork (leaf 131403384938543) (.fork (leaf 4522495) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 35738356146207)) (.fork (leaf 1143928535577249675704961974350) (leaf 62127843434573)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 55630449) (leaf 66524279136309)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862863) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (leaf 123705863954585) (.fork (leaf 119311307448473) (leaf 14844950634499)))) (.fork (.fork (leaf 127008827564131) (.fork (leaf 46574649350) (leaf 4538849))) (.fork (.fork (leaf 447939044063) (leaf 123709085556937)) (.fork (leaf 4440571) (leaf 4555237))))) (.fork (.fork (.fork (leaf 454113813233) (.fork (leaf 42334217674757) (leaf 625))) (.fork (leaf 53221707) (.fork (leaf 130306155323469) (leaf 105014032031887)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 4424089))) (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 2163392811492445440261135065858036871672676356) (leaf 58219437)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 96211495673871) (leaf 457335431929))) (.fork (leaf 4571575) (.fork (leaf 649) (leaf 30239724216359)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 123708011454617) (leaf 4563499))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 23641312026627)))) (.fork (.fork (leaf 53025075) (.fork (leaf 88521357615247) (leaf 141304358904033))) (.fork (.fork (leaf 62125695688749) (leaf 1010224360840251973481320742936)) (.fork (leaf 106115557138605) (leaf 46173003905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 443777786579) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (leaf 4555261) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 4506057))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 58384705))) (.fork (leaf 72020360585219) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4571567)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 56515293)))) (.fork (.fork (leaf 140200551833759) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 747768376060022817247728025614))))) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 106115288703129) (leaf 657))) (.fork (.fork (leaf 33538661785629) (leaf 53975463)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,120139825651574157971477,984185451792022408108281879,120139825651606370488345,525234645943982421581497756935098406,7965368879938467618546880557,8151543455024211180292771903,7150500046082505088912561639491,61012657446417443157702017767968836,14183886583664711,293691324573691975853414862607587234384451833950,7824188272165554867971133548,7850784640197076709814669421,7965368878803558296246390900,4333295842798860827127053860374248034430,14383355602767999,293746265202860218650100617160632342501962911876,127596536630518583435,24056914305658166284430,116292382422731106390159,8451416384296620163979120786,8448998237509485726276882581,8451416384296690532723298455,559878120757257931113495510918467767,147384471752,8212023098997335974059544785,8151540208397254207411687634,3822993396831870252159535780051,36775956692,38386766037,40534511830,43219194071,44830003416,45366939865,49125495002,51273240795,51810177244,53420986589,53957923038,54494859487,55568732384,56105668833,57179541730,58253414628,59327287525,59864223974,60401160423,62548906216,64159715561,64696652010,66307461355,66844397804,68992143597,170744811758,8653571245969781760964746436682851122103324911,1895449268464,1901354979569,1907260625138,127989809984170758388,15624128417435903,15575371702440192,1038482444534174224814339,8451416384314775299976958239,303476245283290184458277156,14334971185565992,1761687081259,65232436786385990002377797505328,146312696113,170726461746,148996395315,145238757684,146312433973,65232467945002783868287072440634,64115557366208791591405985304892,129132171582,1614461199010307199434938782015,118260847290719539522,14827600714502469,121467608145554379080,117432083801528930647,2463393257448241758764003238327989992810406324834661,4377205961516552059888713082933560316262,36429475828758080233953492512903531,244597424051107799771622916636940865901,252573684006177816238196290913606439278,8153984033592630577723019633,63878578895476778484060454490483,148461097332,146850484597,1840079802743,959924146214113622600290681,36206147532748063771022606091110640269758843,36445706319060404449300821814742605090623869,36565485712216574788439929676558587501056382,3644632100508856551023087980927,15324652449206665,15271869448294794,1797660381581,1803565961614,133426549136,15320253865824657,1031704150026294503215508,1798198038937,311057201673539447808240220712296157600,150605697441,148997968298,126769088193474859436,8262800935296622349122802095,133427401136,1846523040177,1852427899315,121503641340619854260,1834710438325,15126698479161784,306806014093868873628156406454549713856738529723,15478992077164990,1028742545615871454319041,1022249291701925692150211,3387146614605033934805225116100,15223485031092677,1786386158022,14682447462109640,8451718616184010128357429706,337644682622688423273093138116352283084,121467801659600867789,15474204284391886,15421421283807695,148459786709,123125328636371276246,145776218583,15131114779873752,69235813989854400959545846600154,119089606531404501467,126764729727234609628,38682501290526603175637321275183071092642274,4721985020816235739213540194724495856102,730416145139295392617681729139864373028979547398476263,70581075013579181215741166588394,70581075010332554258768285503979,1051739546661867618931183,8480437402727610269727560176,567179788214572678761046820105851384,147386044921,3693336544184603131,1051739511868956834992637,133428318718,123918107309544968703]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 40629797096602733264102090865406811507402762557192123177608334025266187103833339895511741395443250582536960130688259874343344338769135968997588426570538551251572132140615414934483755507339696046201096333563214499079360687708141063407780346605638220817084382395714506201067652118897026723931509531467023258405369524462056702879413361879682387384673036483668390572848319987888682753206670727911240013063544797180781368057269211131589551891936960712717763492926248349912469307843989265681113977048310998196438062328493466877727803269730045827731774222142790912128341456032557177633372308163259303599943819428498240315583183610632398814626241026972622545278620486832504691452479746919712138222538067964933157850682605550428460786940708389891070962850821168665925144694458290802278960531762877471291996168754388581029441794065473903456945394906263470051847941219958079289545273222607154967297277874955765067803529030081818456722530149875006591692084573239338030035381008470947512184519786257347258506474901038333738245608699682195874454709319025743171405000209815510422131766904148331806042228586339394925351074921737930232723347574896162334653511359509933127133044734474242735685622483205830769616554113559025058428308348985513656288672975656306279997293318864600080747186987393498218584089064961052328535617708434002925499302344213586850400506227740074061742359286040728310632608124016034800515701315882430626572725724412620336446054318245609737204963271298236710532581851287290667114394209428697859039706880235676460546990228515950966604407042226359171364613328162803141204494814663437850437238391321952573041436477777818013143670067073062478742617053940597326375173232599592557959615604774679226927347463844401678989051259856513925664347527670677588272811698177964259894543282754169241487843509667708271624600550625529857832719681803307092082782715278437755428818677770434137415699415242461219781947514291864962378195475876660983751201722086897173869609916443213665393852577600041684627681835619998138863175581010011351296659290139690211101986014097251553461493901438550220509462505581836940770589622133535320735718321670800544323957895464701111188708247848608004058585548944164676934681756696303814275807186549188910111907975326334850381375268334034061907280310345169399495607338274929940303215852593902660618879089198178472401775424888323386467590110370552556655898509393063653427206840828667509276782459219023037125291154665585722805942521817975017823278552156839652024257162709452036053650823623020913331175892247513525694537951172931296424226421902070752782348946685723673113053653492778304844849430404781020369099602339909411936852692551287981076585224322239121546133730947770273360767232503250525626327448014409407467742835602406503035339545357371923744939867410259443110612127252601512850258577048800641515111445657440144247576613618087617188617905310465696714887072882925004076626829185959279258129273265491505165903378142820146588152001486461582149166720397667864980382470987707955441178948678984256489308421165662595515007681611193428032220651984650869011663993471768093900233762332764101297958236892885854415219029957476012137702638348114265886144167874208606029324357444300300786425432967542296242715968550431656495593648770645873415996442612375855414538840038984663369275060183285284807397478036006921401162160812547469899214141278932696876494534138485003902387238)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [68798139404467632182838824669699,15025548778312196,122296565148254540323,127161046494980149797,1051739115552189626389030,8398524109233535368553402920,8345329897430965788102201897,126372767029025149482,297674348734314108140807616336554097478564155947,299636857867927768857386082856496904557421498924,305740289611161949215212099532488086062,128386126751916298817,8451413137669663191098036822,38944454999495923014058473184825959,1041702896537121842106988,1041729071504341245629039,121503834854666343025,126764681347112178292,123918058929422537334,124314230557874655863,8451413137669733559842214520,121936281575574475385,150607008378,127161042247548441211,68800059097207241285037682954877,90989004122520579011160741663113041916900956967550,69235813985132034476676201386639,20402606739,1870148244116,69235813985132070505473220350614,271180767299596173564473761249782141592,70581075010332608579074835452572,20589403074207529472151292857833917951619998830137348765,15623750214062755,145237971627,35536663516926800410117125085893293,2221004221967079731063738576844322094957208153946329780,69235813991036703948119510979257,4736615763168766612058005986942802563772,92450015072673064780609194606823472180677043032768,4692738435204877347167925724912848835265,11374692336923245319910532005471452449430049481,14730843690865354,36347989611633514874268630997832396,135576195789,69235815202176403069772645077711,69235818830280045900932190638802,549169008486529847832570688017601245,147387618014,36348306535165232635871158169146082,14590089022247651,2439313500914829728055489241521398810153702,92450015072671070614096963574587389686930601939687,303082401606292808860307489078749958889,297767761025218769955777777254577214188,15623756119839469,121900248380509000430,129132827375,329669233399475295934678516137870136051,329669233399454743752807036890757108471,244597423456874819511909412645270721272,334986226591506927531424716490396046074,46710264571,285804709538530755002259443106014761728,14827588903342856,127596536656289436429,249914985150582943811691784691282252559,19715303693885518870080348889796616168854800650140226328,2462921061469408071349604361029284936403878695506713,2463368236012129007404838435252088081348796614808360,1038482426519775446143787,36347989618887512621907166960292653,2635308834400125780231226743732519950226229,24015571421208787734643801228251961,1798197318463,1804102898496,1785849221953,122296560900822831938,1051739561584473791107907,301819652241779611036573086726936753138317759317,576495316749756603471949587488772950,4646336825053666954309271387596708221783,14179337922351960,1864239780700,8451390411280832438460289899,117468165375106028396,4333808425390441839823856019884061332336,20182243343722920945369385205991978233274294221957862276,1845984662430,1038482372476579113145254,1614323379843377491646106244007,8534845853138241311142155179,196739374185455023465907422772568724396,1845986104237,301819674035807022539834598100551240577525584828,1857798706109,432609968891499514809710639567046599332488734915441827336979201094741618359861160023028,4646337149810027201786572243487014622197,418875760356974662116700963679976866510500149686520945945574736462581374040998336893951]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 199428676500833570189499704198850963209646491637862554485417248183962405859662377451459708244931570602526264998102458503719583534823048840157023440067394155653610249315701468856959730336235050469239633016007739352473552367086604634258794607693158285977776060375401792379304164943127522957884751637600837896870009638881145161212089455348466361027124048025241908747138876055019202908089028499549810417896132411174465715202393736152224664919000179854199288657582904790931878875453524510954881129176769918669129109973074363040210181515270462159828341425344027315423792113226617694609103047362153947728229988850541989298850630465251916217076192374101693187524391474281956551575358522617047612546564927194006393492076471679711171831215149375904502648263409225010782712831061272983498917823992436387905663698324605352672455554879139395983650813816187141574172994016914589164348571233646948288222446880875009260870910789517870837721853330980564838656564285572675790471884823655877005582177078980093124894665770337461434634535062729682025085099453293555995306355600323586586766248318170016936530329394943500551269435424634751358629585004649353376096156860001529731020442085661641313137910450868072584704600894663001995463713191852590721636266656209116042654455192367437022961822704281554341813384935417077890297193755389888028425259271903646521802967778763115418315475602277280108172375208162281066848264916464179816839850363257948319271698538177877828904036318561110849277419989929570922451847103747183652640834451196565504714683029284664299050461850845383258467955103621842373579477838231275536780444472259456360221110357975771857027072679532308986982582190838247653431312042378073987123366398373679331394876254957032525759252156791096787055604940386912297150665457808888371467801232505965262750133706445966496272310736317141317686826469068415694858171888420370093751219548070351260083597243435781843209939473067518230046253626071487213457418861353394026011232863131969345664753081900600325851230367271312793753860981666791385852107313563747696756742398865264527096525280271968253674735727725528334667109777624846144449091646917744729052289470221308820330970571086034350855565319118549949828767147169530144933465618545135662748207402929255814431187646092620552553702714846410198460871063272167560786428442180023088931593585839716831830880829990787397110566848737626477996494808722441873310433957534905624394801036515369576582373131678732732428504716455012353523828952376481897794824173105985302548766884045360514008109624856359744717771628613805869966828474857581405477937412427933524371845495223135067809343581112783944214233251655152820635412484206632657423532277111478471978825916334969853026524323088814537861535493963938872937602793542023582783089344904338144024717690779537145993173063437923590548075407397674822609843938208368586917182377224386805239253849738291376591319558095658862243986092573399996758273255712741576075186392826501015015935758382287180096814168356554654957453734369224674933229458607335471143554789662454113845546715718493936931603850742480790598874023670516339947660769486561571783174806634141272826042160020133074031954238631506855276522243567330389867714044348075824)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [271180767448148981820602349381258843323,314022468031065663777236988857454506270342850849631286575052870885802656578598246264185020791784377290514603987539156,117432079554097222873,14808364562631199524194012085828302203164726493,271180036934751020713509114522490377447,244597423456874819511891398246761239784,1031694024579704590013675,2463394331079943943699611952078539559801527304557804,36843219267795362675362925625846749074658556,244597423595527730689330853911855600893,30506011840789485154589468643824901,8451637450077511537241462031,14836409692427536,294727710328457868977800577967956303282427761945,64551321932034152465048713401631,4991683760158820886944415487264,528966688544052990357204779376153893,2463369707861312110425965776609494076140656009516326,528804429267223776993690056063554859,2463367968397736124991567964250965247118198108689710,536268356001367591709825789839119667,14183886561088821,528966688544052990357134410631976253,128386078372599272767,8183255918123063861530694987,8156659550091542019687159116,302666563282272467906714904469097211953542174034,307572727225949204997852762489079851484857865559,15276268031677787,300614894724007650577693618388013562694991975780,8345251977951424170941322604,8318655609919902329097786733,8292059241888380487254250862,8238866505825336803567179120,14735224557114739,14227716433974644,1377623211850386526378156541195948244702587,4575714142308998702820921644412,5358039045545741793034449819006,124314375698778887553,147385456002,559878120757249813249022404493907338,2480178047126387023455218945900208417988051520820639,4338039321449963725856814863776,4337971620718603565688125330849,274454940333379726998607272,148459984303,123918058931033347505,4912455596463784758257938601394,36348613544293647100473241506715060,303467979844908465599124921,69235813991036703948121926899130,8451637449356935600889206203,150883199098559647361244460374883931580,4437010450196026847613479065021,2931588308253025844315112641983,29857420400348812579478538015905216,30506536735829361033118351235913153,2069083619378608670623304015164262036444610,40891873363221060489675868710016451,37970849813664483375029323816408516,36348603640773775629367404450026949,36997363477330665144080504037938630,24015403004543931401038843736167879,188763032536238681218568994381411784136,25962752096817538778953089885312457,36348613544294089912409603643020746,3941811461496542637806823085515,25962742118342495460176383590798796,338973910638288843731364207213693212109,321692972949234104031969997296585807310,236621000826574076888484617188686304719,3644650234838908665829292250576,3644650234838872628229737813457,3644650234838908665822849799634,3723878398533908756916214699475,3723869935610413541557664486868,4991683760158784831759117456853,3070233958939589854893708088790,3723878398533908756920509666775,4516285765982939033117445461464,4516285765982939033117443495385,4516266421989107470946063881690,4516285765982939033116906624475,4753961791930654664802058638812,4753999269073784576075503769053,4753999269073820604872522733022,4753999269073820613670763238879,4635142517454610866992379991520,4991675297235325671585865274849,3723878398533872701730916668898,4833217762395335503445597885923,4575714142308998702819847902692,4575694797429831507103957063141,4575714142308998702820923479526,4753999269073820613668615755239,4753999269073820613670764811752,4912455596463820787054957565417,4912455596463820795857494087146,4912455596463820795851050587627,4753961791930654664802059720172,40242826342706877899512577476957677,11107018054345552226680508951688139331301643760,27585275498158020602459598824805873,11285402230550911228101708326028255881430308338,11285402230550667799572383248850999717642900979,117023070021413377525,958948245615970334414326,14735242274248183,1762224018936,1774036620793,1810011362810,1810548299259,1834173502972,1881960846845,1894310385150,5486784809631421341623958738431]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 788783042204869393832868299350915669297033848638489653762363459922093345985400025722410917423637311931853930364509918370742042402952085827369511236614955999266984836861591839570749006151476325981123510530882102795278836801130102006421620946767482130279773531158550435718987684480870963340496861461730383904113954973811520531808548885990044298263603678243936232308661162028272938827867598938488734247723868204251068339301277274246440050025158126610537123510671052076342589453572913573029081370855887328068082528498158143533249657087142985515989953864635129939959811435468126678315937897935116846461998815452714681642859231260084779947791494788345846012207788350087346500947134677247543732323441796454621636933316674345460585309442564588851148603018380051117652440070395212626400369575442835140145497744909315671367224364593940932893076109433661277096982861026559768575377341765604127778319861533705826596427302358456332414736723995123016952591252014230243962331064441983267776922749290955018918047501289622380281630963122154815489945143437540625113634694527443198520520298623413087728548813739583266406576530745465624368240784518526245585511550106594975434207912093280607147141135105662339836127774680902162018493433107267022214194751108228429676572294148369761712629679483951565628573263146334217748425826310422851429407705025896646496633127619399833621357109279989162090453173284344349215291757837189719674951560543356278772802045033118753237776294923467544180747931397015918213777666141661818415936515109483906413482477257186373947008679951999246644171427503629242824624402957278649804659009181991501366016702752993452453834797503197282075443885366150157667166721607999360107022767048439054091797305144153796107273443064785328021086450559875502801527267941587800881576156257366482994848648092503260052867180169755428669607271988225858643125170414731034103947461570915040166981243850547379214488219700947613467470242072342097531336904470689242093706996956636399380579092736945232195498825976428312949629427451750465421377250695298295998423111841755397894157529010190667090655316281685534780911544212722254458755329886489918650462902252280745709251527793775978358520141779357015055959756718681663930992948305094525432556171411324973835281895526943644744286842213147101232603009557088729677567543159189312816065013675419850363460053482631267860117618271697412077025796478166813119189160622018799676239495607310363225434803028265988244976692843130809398351504145159538205402193256723424064074611679060247195302429685666742974263682981038708749564326757496365672410990665383564863377901055851295455433654226786528641946070488969513457264772446685839177610689367937703070927349423941721837027679523110748495301698067481905803340536972009938943060487169839244649459546101231850442583696311721814106561400235881373212449468286333939427656517555435411595487752860601643921693436736099210298991602160865218007676532389719023694445640201334006474557035886588846941676083762886023665643571754861492574193374092642175662989346014772607335701178466401345195326751489319499547604366893723955584610224478845244828976748786954842671853009429232443313420251141480187102622342273722398330108605547200107976179658791654899806951286257195670255467132746566145192728149285802197910416)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [44785719597174923942692205560665600,44461201043516497215909049540089345,44947978874004137306083783570953730,45434994447018386152554990564087299,44786076203709068153779755927016964,45435113311025921607346067968169477,366887698549772077062344155479580448262,4736716620114328340358944851130610750983,578212002633638396551788109022762504,578212081861802091551879200240178697,38803245693227757678421519636638503999542794,5397653126802873961831221794316,44217812128272677170821682524657166,44217990394058842542234905365321232,44218168734806821381909232891008530,64551321932919595932099828454933,7883151592712914041070687768,43893293574614250444038526504080922,43893650181148394655126076870432284,359576944572955039761373216648038553118,150606419487,150606681632,5556109451831402637018309695010,45515886342906384077954306606962212,147385980455,5437267208060006130627993769513,148459918890,148457887275,148458935852,148459722285,148461033006,5476881289317138299424765744688,44867027501375695995801217406473778,148998231603,45029286778204909359192795416761909,45029346254945352744076045538367031,45029465118952888198867122942449209,547221897164575450549104420306556474,126332283006326478395,69235813992955435547764557420094,124314472455802132033,558093268712135992523297119877666371,127989809983096886852,8615846824533484254498002501,118693294010553800262,119053577582696928840,123125280256248845898,1363491687994654929818961409640063685964072425950558142163162701,36843219267795729181776880734129774940722769,554523564621892117937061686239762003,554523564621893003380777224298436181,124710789224084608600,125539504332078913114,125539552713275217500,4586521565253371375722615702271308928607,127125013299914675809,127989761602974455394,118296880485785015910,119053577583770801768,119089610778836276842,120710959421247788651,7991968198422224904444122733,2446561502400708388580451456533089154010647420311151,120674974607915554417,120711007802981029491,543652193074331871110774166021543541,165313915777686151290073775143538947799840319389674131002999,36472992052585609469737219363277668569781883,2967424424514961720574726897470906058249854,3010980567480841843898038847222172389316225,3021869603222311874728866834659988972082820,116589481824094393990,7879798859867561728193730185,3941850147122770305940413683338,40080557174451183692190109838808716,36348613544294975410179332346222222,36186334530542978556260243550869136,36348613544294975356125141701498514,36348613544294975410179333151954580,25962128096456232452716146101065366,25962752021863695240988312292726424,25962752021863695186934120842270362,25962752021862809743218582783792796,38782482959815115313539482408294046,36835133924361464071286379633546912,4021087984585618641893055469217,36348603679460730076663035773032099,220661827365028850651958753277446887077,4912454387537766925862673225383,3005544026357473576047363135114132470994601,3049100169323353699370675084865398802060971,2940209811908653391062395210487232974395053,38803229741518084215638617454737763683702447,2967432401262328468139465179081774431311538,367551906622095302360655764478741518005,3021877579969678622293605116270857345144504,197077783082312887334737593,169496124042916973231889784417352586939,29856826167367814509814035403675325,212681753306747125441132805437084669632,528966688544052988321452403479156425,35748801384573838295972454408043638642841296,1327738125577743312779859290998268757343849352314044088030697174,5566508748943100929109324459474396632894875589267488347866,679499616154085348279331389404869587191695236766209755,5566487796855628153285089416294073556915146980490028881630,7991961705168306560635377375,1327738125676517439437231033822146593078146623914470633015187171,227086119329023653512808891022901596577868764444211141050299165698130995943153,2447661063330048512720323292452462393105861922887411,19721992341941682805469672339437155862404489917728134905,8533844406189608695457748734,8262787652649976369115895551,8262774666142148477591557888,3383846868002769154979769491789345500660137820256661285864217176545030,576495772311708179106422151288788743,6141343851360133896503157656727496664767694309008421528525393380199993721329420,294727497991595566068328188764628870408226051854,37970938956228087074861534895806225,1051738321682768973371162,2554350861391875654152300898329884454935702467024674,64551321932034152465048713402149,69909257002875334939249959606055,8615847119681389467405227816,291121621600943313329662244648699139883,68344497162750221343874805241646,29856974733472189069246165476153137,2528404791258961304851631939311562766457294918096693,565232676908339335781865885956937553,165332871432365451564684941305585397709162430101485902731098,528804350034225114711421344706303835,7965365632212632336587396959,20054209199227553594273880350515387361955861205444826979,65252272845513889497166174066537,8534839054684247048303482733,65252272841234244674155075639151,4379005904080484620377037738366309275504,7989543853420790799844022130,763345603682378047666992959920661067915552642237732732,4736713131391332170481079675160967387005,294851344444254284824846961162718391932029081474,300738741176666369334212390786697559369607911300,1381570182375229582620829203794694756852477518166208591777863557,70580908382810644895949970020233,169727544830055051460647041215066535220357011297858205357968,4722649634814009722271933780220228704146,40242836246231324307301269732038547,559878120758468183801602772959041433,1393962083591657975272665940582864705296283,359576782283967649014792691971842217885,38944752140164938215969236926338975,36472992052585668895694808339989382037313440,212686864563100137711684613937781184417,11023299313171711242357836872215440518244104396083067582011609094055,559878120776602071095822210579634088,3644632099475280368362979760041,38944762012252738395109119047931819,38944762012252738395126713922525101,8424816769656296485252339630,8478009210553350222332925873,13756431343044607233144216942736403666215912178257931704246,29856974723800044138097053927774136,35502558575447011871031264880881769170180029,4333295112612308055039073065625939187646,290802561386154130602575208162451478153475069889,120674877847670691778,124710547331526498244,124710498953014876101,766340221607835545585900110838484698430331395510212551,35498353562033210068550038496152346094147528,1041729107541934894618569,317876188754146576198660106424641994829503829962,29856974723800044570458011318130635,7965372125466544049503442892,1048517509358860717889485,69909257002875335211928843458511,1327893502873184906148781245700821669083687278591882826380056529,6262578579650123168832452563988970053569583454452979506993253707815072676550622,162077407919496846952233910601652842746594961856949131515874,576495772315336434556851234006439907,8507248038050211569595914214,25962752021862809743211984640284647,38803245693227757678421519348375142498998248,8507248038050141200851736554,38803245693227757678420338630653635521320940,4912454387537766925862133176301,29856826167367962137818616701556718,290802561386154130602536522241075904840531646449,547204633116058475632694759063918582,567244099596145945448374876422084599,10125600088190162515357003677597290469053798392,36482663519133655358096468872952663190837243,124710595710038120445,567163189914525794087346692384692223]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 71735478882497944294845492974041770791655724036900161857857724908634156019646877052479706109918729199294774316618448371590109220376713887539639841353582913448855824939976607959565502387911000656972013537440644450090222689526969749055107611592255426810239383172314528986642136506191221090410276466619381640381990370748547720685655174711600663994818815775182237322033374969727449957060598636570764765216537892084555722678514082355781271064568285629022482582112932318529836252140523308842876253632055664797193592327880896816262156426912819070915965938624406430959093452909911996611133153615210305742092755514313447778706335609992551009609842309063295543534535599143966186348942569007903232119352986777891653243829193340282636045692146612059703035457559345989994526105110139809500010702082489798109637757414480130612820019340103388115322623763332207579724330044006547147796953622518236835165113691105699551736796220978475540184624731439146416751451562980787770445857931035696638910118157324295705960437300314482032188920700184366947657058902723154385182512788033101967448911299791533200074135005743127144661354503468536170436295898229293659115617389586825162713760538648274977157054485744769436508205116025835244884456286100001450826044230324849016060243983009006721001816838514281988912549801355638942975912852110511968660461872154311412723936513603551755227722762703276806355046162809075604447139431962509642861615299297338231869345843315866568631673066887824746968689749023869399362980571770513466595568181441763508748854834575427253218094141122737913595159031569764795169892917884942399083297014636724299833747441951651402002428214805713082125532186707455349754785567866236070193641469302064303762820501068164243992947570089218194069765503323912963333103416478362465788755323235947785315185582941675432485543508240061373738813856799056641733396703639374747599727736274754688747947723646311980917934885820167398329483482577542143482749977180010252724371183789632160301596206292474173111910201161478231716670035570551678909248488996428031031894157277079151164981386780685987878337590241669330438408427072007986059900017431852638597290854240565064186717862823468693867592850802018777612361222435757196196556705227324626793154772081624216351261026790632006162823582593829255700118090527575306501532002359165832629072580981602254948273185811568334666361437125636325566379253128802342038727325066433539901940518789407134327481351035710702236889051282624601573128641728676206217430009338613776479870513711514607588515658027905915913050088855508906658327503250679810737531022742699382653037252162290607883861433785921461782612410890985182918980166745301846435123849256683746034653902352242032538210592488985074282938969506426155378026757320639092818977077151969560934725279234192160348600370855272343290133319117205465766235060240703751952915841638990550787087625723025813496538576647124490491549586878247088441028303302214137837825666913186046004032267925554427745578273683248673765544901131903042127028920036160757834417856650441000424843449598101610094677964634031528053996663510567230321243695666004393639827529290569537592993355043015111429253559112627238384626584968024345989018494007820277317649583328290637336007340817191727075199378970400485964211981944588417726376201544442257440796264429045267924427526308160824710380483313758923088689120814245236302243541613687684667820324802433235388217707525742422285936590403615727064929670699999356993017667270310504108993837007663888817904751033925455097385032251999450)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [35498353562033210029864412268484212503549979,290802561386154130602536522536223810019884472349,174235018351640168589523038835867598441484093300602265671711,69909257002873137187027163322401,19721992341941900602135886924655322919983420502758758434,2604337348567827428574917052485071349235388896385063,1354808666516445528244534307616977230412156633074309179174393900,68560266232999867395110442211379,82948916053143509981292812075308981021340789217333,21268923138627950267276329494016416511377334763762227258,1309861528508219086112880831505665932816460311896257952368138328,6261846796260343450225083898603618694196439922960499563822550061267504976730206,4736716620045032713559460121333972998240,329669314529093158654852810641228863592,1022704966155487053967272074932408887172703662132784678978940692293761461630902314674358950010,69691378346002108723867739035771,4677450348870318467740678905837886707837,308768000409546273543840592496211931698878584961,4565832383102406774290836887682,36467510310570391955236606095553901751277701,21268923138627950267276329494024885042862877121948162182,314531682303431454420140861661833928908914708248523760941109785414953606418242703947070543177253758877723559269444047816672449578466908372,3383869918928104341279302969438834970304885284728056660048563319707870,4526218304206746112489411844319,1508699382626204477849620033423121819631508835466483936,38944762048520955705412350458697961,11393173666381893835920634675557595820064200364625065745619928783101,36348613544294089912407404619766016,13609997211006089767500314001567217160038047202532706490626,1393962083348219518245216042891801343301894,69691365044866163489617900804399,6262785655010401446158420822477384387749217715785325763354175171922642559146307,3049098839933009493851878778757960548817220,570911811031784087508575155484432709,11795273490399841203021563293587182513174743990303479433633885517662608673926797240721988444508771075380473391630782242897744292211279719378106094626883606994,53634490576891849081472810648600718232544126163209501694449533448678778474588146380371606084872573168279476726594412028036563504918956153311370405587941496064013665906563576,1404428910535390702478772190266788025176195430607524030159559167]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 17341810944639736396790777745237651153406890565361063118454267776780052255861766108434646175962324658838999151623201184320903587592420910089811122432919516153236944797732688899427415980823781888646762135426591094636506358319929230315325713718738233487963938225377927970918458297603606335674548560259016466750849384912685056588788743787610828113445034089111686847326828450102819726155504103308608103468341992015656710443153655844466609668382697347416774721183337735152933965371551660046588151486423118647806367677406154247603536413479533122655102099152840118568810041787835542209806444151820820954589190425731233939933831638874521102288427930398471063533183602231429072191371374326271847167967977273696200608180086999498539666907662091796368791052416760794386902186261837384417732196177218731896641696638868870649640496164673215802782926964477177794396095991192839676819037028787887470923681502470446029743866774205782077254978131238516335919206441587351626169959378173447304531253401347460680083722912820066322890375577368858717125178964390833367963161357069641661325309726546223475827783865931606806668983868344953947475912126016649979092679311320288096457135890225401082736707834551833767263257023537579476443840876368729987207585949663763728916486991308927974966941783879693828400375549506271926832897391810390903583275645556326476353125454102377143614370059324049765807877632970141880802410262111684769132197388326494904021839040638020604752688577463214287190947985395231151662155346629905084000317446046625879786070604281616271731829903406867487836198912617358060393354123997432110231796984867393891563155748073432700180829322142862031599040252837092757612579923754082460026990281590268663316763195044051289411390147331746366601687290026333847556611291889876107679594521956319552780365244743268366387105452961860672595628103015128037170688107052712430937630515855548321436312126329393492757679717595959954564517161440541391591808479346684346768589743635404107956471032610987658330617665702467236827764634654380165765983315051217948496969495452735740144831518519445757325443861064270113222935862775336612844462981724821325563183173424031051904551975852371328952270928898422175720430072076494122557705581439115788954349325298866326891905651446135802506549055183609477500456484998541554303015669942519831852033681627778698896156841988479925856675936019634608231933860231613107806219999275501131038691494055911698636945863975020845000842530641581244419627750880225437617027901540524977022189703084584621453807046673100928853503868361975437069831932035982398843274612205296082613593501287338279668052128014990963902746893494407930514062074327125431677025098947464052333788134828268719151055341261697252887992350686241769528455031731291846201292324353669481837136930682624769013357662301013989840654639019281619074168406505299724986393249150510941040538821766115090268306461295136654136193341164)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [69832011851405437142615940422633061196018599195837250647220727067378700893909384435699813057441046609651381068423269292663,319035490701515105785146853529234709112,5437342174301557785908100209273,4763902792930310916362976631418,317876188716927786628867845950215517285981264507,38803245692984348953718776250015560152554110,19515429542915101703417087994320219552344421459818551937,578212478032840907416926284342532738,766340221607808317678741907752102808027208518245128847,570911811031784087796875900380322451,4722653366836945423611607140072548801173,572063841086713341292508052352634516484010366473902213000101518305501787157733694029588136417955646603520245377838454472284918,572063891550835182415866750792820446328054461720798690681190735925070434379416751727271161548855899965360665988355516742605666,38390557897395606123907407195461450022262282994419681377571299009542346435513346636962358618212660865838299760402808220422188482796411,314531921996007860314009727366036200570419620701082071049336036900550138861114287833808321017621659497402599110753691541512064270591957932,766330720687396234763624229790458501609437552023346095,19515429542915101703417087994320219552344421459818552272,414761668779686233697204250805915712773034511875581769732396348046122779421724811303892,38390557897395606123907407195461450022262282994419681377571299009542346435513346636955416262389774137022852260298419556748953141746646,414761668779686233697204250805915712773034511875581769732396348046122779421724811303898,95995205063682329700800431502047465397188330411363406060692654531862970168209396504878730503487531141556315774041178417359735883638236263115605397417975345159167]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 25002380637751417991155631614028142863429656186292804187301165321763337488470602542322037282723883481792665406793016806868925884297461700208589458444881698321596396098523737810578102891511926577108205854764488804739114436920116544733835424850301109618416967090303079131372369010155299810447816591419747337904723311263959375777039076718849922795156433149891243444277774730011800060762364359627762559925899570983020538788681750629709210714773324907075387698376135718429021272400599242520650244734933266380872589909381910175362408605648000421587887400191780752673212834933987559188330952926056169157204143392666436699113460823150956667130121915367531608296865021750313100933724737151914301915478995004161932205763200467109851781470651065705865868764730820503495645327600843757172838135194453166297784801949668713722128446703728721553425099962261003288552728013779758798979183954487785989769342536905383628156899632345909499418196594634477849024631425258791635506188417596972225146526671551318851898474625888433476915579295577347332507788483535765729947090029323177483527347475902970712008468738465355960824097555603649291486333712071657840245667640650573412778837913520933089099456034158610859281451786776204055941058403495595630889491127902968329333566139514998658983740944091383214620355866184238886369016148646071285804329602181519501204363760181808071511363878730702081898772793330177551442535672801839997275491053285509947274241616462145422081924549209401518963076228299837897381641239191027782840007909626005658536565489158482744228766747063554594083581949372735997056917649871388354769991032218406964693938522673566656389869460829414358482440397523712910238777968734804326350949012818333873206281119095780465333402355605389743064912079862692797293373207188456262316334695504790074558363425919414169861415226410997041271748554291882492326037098197496892493557910656846041186148519474782259831950670942735083834430165324715171099329016023800629527832728310431542501732522047648192517738861859609112620588528806425772872139888554852664280307666000830474782237767711690360437169825577450815199151198183841291005338489768266926874477140017013890973588166378792138209439484550902706711919247705486632707042149309977216810133111021137083727735275599409439963086509599685846546406892594942416090298574557414330361451300760899225855660356826007534777968221766587946690100816083569822477454790343950433139771633862173160762631982241640014299395061976673990474399772601508673107178383629273850437945895115439685183881200706965534359830152006839953872212653951190141989404084583363537965241076247689078230363869835499336222783322334521579013138740343026731734614977624463203379762555291797561342334278544129945969995414180267920311608991492320663996411717271303305148663805180072561957)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [38803245692984348953718776664379711219473542,38803245692984348953718776105847593370557576,570911811031785120832558426624695449,297767842669851121237554199064190033070,2967432401262328474184094277154920304843951,93547211872566346766082694787761978230197593414835,570911811031785120832488057880517814,570911811031784087796805531636145338,3169280043742926342063968492732,6261846796260351678350472271230950822370588494340960453448884943456086444317891,303082401695420864911396062368702241991,570977825789833797331625842996747485,37731153547164116741333206754903886894316853342908078122808417341204461198246535357171033150394173421907441982706,68560266232999867324733376273651,69691377136631531492494957649144,68560266232999867324733376011513,24086198779155688579583142302613538644418206971,4446961123782957737723094506748,1390563038001208061875342964171568098318275649685976319759850756,175401517386083552689561918865833988542398756396294,36347989610424589072672802137447687,196734100451948944288804873913742073097,3010985219048204716938787332697418735459594,38803229741518044597930287319503132826180877,317876058045839864891368178683899636210820619534,1022704966155487053966940791107762940110906793851395381757223039063097283076254513511616585022,11171030304105079192829343756013236308151236029333758859883642461506,20179921358421184814077945683694106730606387797474516291,35487464526778557556049258566178674091072836,11391546193725311955200803144281409634499538848087033152165245984073,4391781955743035540142223644954990845260,1614362068863824083740763823437,1048517509090578805071182,311810386104683416773501146569926058254933204309,4753999269073820604871717428567,1383003664255448561511741908346050853245489620782783832,291119349386708020956235820473979608410,291119349327285688964126331932235636060,38944752108731538470166599983668574,300704261041002509118614681617367629118920826207,290802561386154130602575207867303572974122245475,3021869602897763608088399082635996689440101,35498353562033210068553432715076307161128301,8589250751613829999698681199,8615833542823565050775149947,1363646776549388195427888856467337332260987527578525466869472640,528867088849924242708718820557692308,123125231877737225621,420274534030029909224781624163915702000881076339944852569612484858623578986676716936623,764474913589430763401230256365795663228901132240706998726136040337178729906,8451637450077722649916710331,24309206231140994860516101056755233255442980290,69909260629505039908664060517828,5387824571549370783819202305477,24015403003335005581428613681814982,69907498015659915682935819312587,69235817621356081910089396624847,70580937397474190655024633322965,8533844848983805534307720663,1427333270139088012409233251116060234999889925875507173237628379,70580937397621764607614309735905,36348603640773332817431042313723362,306806014093868873568729236397474122205207633382,64551321932034152465048713403880,3644650234838314113696827481578,64551321932034152465048713403886,6261846796260341803716337422304074831115320409722618398639459390748160384146928,25962128085574571766480591712656883,2579199288339713026758921670122583612676315926240759,3169205088866370713557492833784,51297048954964720054398731655236628726138950468307955529496057749612429020193988095]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9406181565689840590820466779785199539904221783140422140262082833634636088792744252708885536296644966227442001459412047215739088975611324708199904862615077686119239012217389801714091560517881915317312112341946156620973239395722750137009050857582466925204656840108370434887027809962377401716470445807343289017590767364487888407746074261526930434522161961387285183869388764879144532384312988517605202873328795397986019085920155120493984861242593275377990919070390294096858105288337700734890331892534791030775993028766629489417607000259208619926696905322712049694476275266302760246628934698171865081432408028379781380305577318363384765798386975889351305421461615726942994080523017873124999356895874062879251595349360304329415478189590983680030185565798172739423643851002366742673018537539874113876334960913629046201150254847118752414123962566111674175142534303201742290573232738209694397268351243048866305623935113278627838688729606841620324159972982824546518298412686576169103819431586617899152774201557963955050671513176679915225608113893963558964909039608223782023361591679335741488257248046690651593776467485163801279849494747653381072197371700487474783472197042808729145053572770508078694303153004666728941423891390614253034022803167814923734620203781391565948918419474661700565790231144326536140749424008595820737980817517153585077228250706945477827473059770738540554008462507472913659230112151857309822208423739481137672031653621836489800757277529263725020096713709806170212092630968847305396667611762189667845129727565886880780759816223718331753202994339544151201538252915430420604525072594356406278167184754656759195232594216758057951906275977332956753917853249888969224717371215031823889448453060666148630903501060530491612965992140130018780917396092544546694615110020589894662304681676563601044819759001902089327706639003157797288887624339530700999665125281370793331822659140038883590396030606395447871883749168236460185353275334371417236062010405239988950291874343555160243088177398358645060848850514005218407754326694718590639611052046047070248152887512400898224456205627979715759610381056491227020804502186965093912285638517002964489050083293624672969548978334140471237268371721115166851420255949385947599894295499003508894024511436812626455225692305090754325611962909997762488442641565717028503548850430958093298891940180086577794291329862274034574125922556647501184142070754888041090493908674156640032668853387930440022820527360101977933864483619425134967644715271268891552796784831866864652096334146594714119944606169892278043139063877309781635414152249184447959392494037060898491412299225017723728526515884342055113574559452753912599618865615396976180626559558262082211749330527375716696614646319618569209807645874708532120197576587572454981602786926534613341273684177245463688106611544470912953439788589086951232068488488390754300451108292642965503766352049020363313470658405464132072603347237445809949839560652942200841185232860994806659930044599551304905134850119553558948692606803218942010825623953798007656030431922223242856450535394238875166689714074659314497411885966429611998788322934735923677)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4511928703728337118676194852062971928069,24016680558664473913482539632369159,2967430406040942752696154964602677319802376,13757311338027131986204800709333045023496250498891038498314,165332871423230798716973915653541896503562826987042165071400,4446990139331046305493632949801,20179921358421184814077945683694101860107488392172903995,25962752021862662169265993644678736,51297048954964720005032188570536652922591856039795980580831727993412242792056462947,294727508881296651782230207650188703675646582373,4736724327786591513478630894235364531817,93181836387009038940700259336324666978373485731434,766340221607835540268095543205426771584859460503182957,291121621383012672350828344127736880751,38944762048520955705405753388932720,1508699382626204477848403088846902719406072000389324401,8615837084598515163938791026,754754828337949606202687865576686153886075147859631654036017438078493892216,2497266305552106176286262426895249026196443083415164,51800976127325102208342228662377645358835438208785406939792898020141223626290601598,52141868038039761087669221642243222559555465043641052760325061147460519879950573185,559878120757253355600389289494290062,51302720960736669601829974535436996126191419659348427426032248655132227923274210971,395759938677602437798740874837633376818688098521845116298203620103589769058593290690225,1860289492193632366744506929634556130280278692068203185960757092361706944721952434,6100823422164700608732934751542673048075555161657756359114555224663920377700035,4331965884616523139166169258565658844868,29856945022911246220119567628672710,8151539913789796376506343113,36348544258338844324355649970380491,244591987919657471765626453498810244812,334986226591504511008185324701949402846,38803229741518044597930287319514127942459103,1048517509090578806644448,38803245692984348953718776574292325509275369,4333295112612308055039073065625939189494,2931567749430542671314674818838,297767842154857184857697456816582467351,4736724327756878534389499069343697641366,4736713374611882733992742186996887297946,572763808951891156921604470799703966,126620033829580904122289912027044543069547785280731149291211241220722616589683167625461225655139903523138936743,1040549332191565621431255073892822737144455212854442242748195674000133340413727969571090855936210895616911888981928,428481767844603364412200498942715706451903610214981547475937213608317093106243063619497,294861819739838949280120990842162060450134335402,26558999901363561844304160740719760366786092262121104938724983863167238189431263842630247751595,1047463881906986056547891934047382443353741855218906256757533696237381326072857585817731135231017851822769724039084,81921771140855790795967817593742626950460818694298915973303083805351306985385265658361747299594573554470376021933,48325360776777724925047674537438772674480476916387283273509101344376172371331096494,83274531668533518735232158417493285078229211842470108218830483404953859383851280121796837922664200327416770568111,45037000260215130383609215142903789313797820022228506629400561160097955541799096355852406976008400462012926191970389722242992,44706472275820006084133257488887403793883617680746366019758236762460752646180940682939812370788542819589130585957878043090865,46276480201696846506644056345465235013476078802786533915559277651237466400367180129274636745582866621102159714517308519063474,45615424232906597907692141037432463973647674119822252696274628855963060609130868783449447535143151336254568502492285160759219,398552525210173720927882690507094815520266461813172629545440013383670714530293040127924,81320544239665689489628110560964556671452643961778386086402017316639061474955925896835040356008072766494200668085,82973918217938468082062304901104249938725124476209843275379950160597736628636610241033484450870949933428682891190,84326678745616196021326645724854908066493517624381035520907349760200289027102624704468575073940576706375077437367,124841914302519125499444296276422193578284543746859844661097654395067757776267186370879416,52808830472046608011848343076975168466559090722640886239953623025897793686121586617,427146182979388924281610303328281240562826206952924528816680173847632167852980559781818,8497326629963096545625658562428096697975032486256359687452762550456288254398491445942248839025494531766285582976786363,37572784663285785039942471425247932521979836,27658131003670710974705880786617716601928359959552185325286916658356843504419754978503083270077,48325360776777751886641654099757382449173968799984855676723482827128500367992659902,8664553383749383722327099203493074328568293113092053781770274181209259970522708956960322099525688270109909356128608191,162077407919496757743802616433367504037268102268084864262081,175742736919145488556823983218611673762040162913663843849640054426507423501936151049306910175315140017859274703028967729865844882421509401006108155858,366235420873428114080622359498431430004558746453762885263928631705124169458575187451478879448610877256710225745593102409696124883,8523184196511127948723018125899725743354814725817635367449456465653408146227144269494520873664387249826316146559786974,570911811031785120832593610996785121,4736712725574765744552140082931889709027,2554350682855210404029809493233147457477894412214271]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1001015384428106814501130885208706748414751270534370795304170421985858898865138695362351092454286657108897089774262354531592077697384769784009330639901950114658778692814175914443026493978013146100129165546221638969291045676367334166590660936375031717733956299060573844242930028422050190422061261132781851239153749478526228244802698974581328390687270994512757063180419321730308912095954841730817084864639433185703068612891338592290101987594911628857721929880543626832938423074786164629686861309571627665789092055947200044161512197440646565971064684717612453452758022046238727658652112729849628524004427175965612060457744184135182034821449000209307190943221463872562837106862798717592404517045952740519720827237793294667572657281662153668192930421354527721083883500202455487052347918209621142086522205535663128949109050046762417350360331901696397941676546350775541480307902201879034244765831907671165964556363388164207304699664093684328188893243107220053621606829008878307810769323750140872466300924518734989715659537422651829256864507952993719377630169002355041954578362578405834496317616319659543789233706058885458796657435407025963628306125211903279687421856696255504501122409983635046071295406957449832952003607911763437963527777359086000806307349466520381835717219684641463351049138218210636610106363220770175869763896330812310842426586717786072351531463764307744963072024498316134613936029098594438889758308863337459015499131543477159475342052340911564119251726246166606148086080134588039976073834102616139165877491783514591631790395014447813862037563948747622314641883207792031966414833915601635716148147256877476083981814952896573075371957871963838846084178501866271292727951692108106895541288977248501592932851881727380058962315515222419206881637210525863954159704610784988371237999896334490321568619599140222671238253902760976189342277987229523355242096878845250002123167098179102364184992594639241045069742236974089927281844831093522396543172497204370461945558272066799590470716249892303602064240450994054751957354975075487250989145151391633910906030391962579077819899244470544363156130793798331305309739226188599596124951659697377032041954555096537237488705805735274035791776041245220592456554717249020254586139584314264822238099139457957661702292197128398644341006010404239952638668596326727298769098001761823369682343508051157765272275474285930811026690830610289132573303717581643199162274542656513682914112741383649524888057169189643748359298726402048891866735761407076157842908332502870752913495699934523161677193861859243261986013469445211219119939817985677352592282734601084043445950338929783493681254476929544798949091175647213957166497235207779523258660212908819914727627281366548241328451279489905221415650288964637585910620722353959416716839328656740830549775400158907248855223367393485655762360839595453925623480636494716305212222119789739631895845625391897587135647514192831029877325070393831031801418171910628386421586124001918251532211777327941101018893929956445358647333733337936245764491105195179892876610108572250326581653636771329580869031212801404563291819882488366524880634596570005079457260095157782079886084888163515051963229256579008)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3242065417646892936302067417219366970097401872236832186233983246701945304467802410109214721,29856974723800044570451415052886354,4605853704487807219401026215198228380653912761585458755225636882471247704864079023092166394692637117726695797,3022383279438629878902982889136480624255626742109926532365982281056701207739032910813874371386025506559847567639760490797903636439415,3169280052007283877461758484857,4446990142873217510803502801275,127005341597067236136233566926478333606179165117571888322358023099026747001786986264587382104378157869920526716,127812653109895741308320575881624668209339555993759123277913654370490943854170132917028028635072922111587754365,3644646609242095474844290687358,8497326780691825588493158305491245937228186235406610775592198027070419635952586377917834443303744269760943397194015109,3287702352607367304324203824003077433785541274651671960014893905230114873427290290458304904,1022704962391202915101389308864904921694215200508550040401690614250578007107931967662623662475,2341312180540010392155246969108659447472525,1038482426398829167845774,528804429267223776993679060410409359,165332871423230798716973915653541896503562953134011756683664,1022715410064557180833930606996880694349390835323157653508050766491641951499404669561535046033,69691383182590831029883487756690,3169281252668782003083959247251,291121621600943313329644225852143149460,24015393121575798863379501210182037,291119349317379750798204060474693230998,1017130215942058372807386181152894240963079962523353471573057634421525158536530227394639893878061187308513447223706,126764632968600560027,69017936546041208619382311559580,49963124086950325193118662549401654443157127579498103411283189264866027899206082973,3010985219048204716938787332644640298279326,4736722380605915902956699162668294381984,4912455596463262281318677258658,29856964820279730287415812662141348,8497326630018140512409420278715210955204479547829345619908056672950029601188782492301324070183571406944917255589306796,4778957787636132016921345912543541831975161800205412628974798307269380806785561553948868932330205812493834025694984929938606498222,8533844848983805534306935216,8691662554417304413943954489118621705394753545542555064710258901294106553642471240782431358923366374181043694309843382,181247613138388623099025592468892422886135172178360,1071090330341788470469047798802599122121717925620153304619806287464384176661398811949973351505219110857440552395197,40891873363220322565889516012085694,1071090330323869965051350438933392093131236632001695933368711316151551632470535319317361888321977445492568721826250,38944762041267400895804369397391819,40242836246231619959664596086071756,41524357311828503497881665786438613883130658471508303560895097418179846608,308777484752366908594428822798686477779825959377,2532110859325752014102489825577039316425294574064700599222805545249083692367756247600391362136033820768179125543566942676,294816733640161526968879282057106862318121230805,37731245291593714289121437696783715500791536460469761347555841094829444915774883269541197842844314637140137976292,294816733640161526968879282057106862318121230821,20743052160828174173629053796972177852961178553230275697737204130735781922010325163937100188300793280483452587875109122974188,71879659007115891579734930148372286339812441318701027361332931501263134919978007629810438624772838805716054077909621645806,70971833087706938807600796861618150050733558060150053999667386246295239923851740554056924065690593158905436195060598284783,570245937191012102962794754628167853011842074851243042933822595626411164778352209753825443523605539002995505420559056904495602,126767874299082416632,4333295112612308055039073065625939190265,1860289488991222061833685332264829410183738882130888622873697730712252509350633978,228110938166398808317360474845881572903528653110116684468657398638502372143628307016844814281974271]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1452501031821815089311530814166226520647327897356984116509677255989724908468830912308357296618928802736864143761624475007964793889176083129746469739528619327755795620272374405627148103400715208438771316890534969376791858755542481877766690480568733472256930093781303127508208389682773125631380657975181012416764372333773213427802960038258773676990221030484574724869314493823085332168045431732276648128048113508992370350108252725024948189920656261113713057656367472004328289158932687922495909064705614485174710601780441107825239267952642203203567430267605910529467146733160217498477353071941915529543378148917814376763225015614758936086416996694149701876571427910486458749780121901856864826780790202992044917606300409325413689592834973562799898819821134866396616439886863234569472033085072881934249671984160981863594002773872298664669519814556518955845937129084657216477008307054685942056029792491858338259973206916740664456749509726761370038045841939869207834004205058419950227289971118167009169291467455118435571856036942451687525867238634357447199675303444091545602603237510368492444667185952041193385627396952861267621428112541709421512111389648169873180185471730267313759838931920578579679195829829674961933560165128126313586241926498436201168002331833878344753162572104406284370261789624829006765992619813146152772671307582925699675707455834272739301292016938910192598164835240507580737371822534502539446075908499806500668833274295091345806906607105671064365411368104041390478005539282570874468150211876810458035853081260922178946595746394040421154907395804249008509907511850270730373626046221008085692669452796795784347252178873432031277869504290166617688335119004960981394943689130056463166764746187831355469894143255396852226873235266610038859775259992722185162799272548721238437247595117994901585174944310581329708320369181287550563691395626493753690195710437233578553826715995738082964464718099093383799939787431226379567144909314917994949112594949410225825217162732608433798944936230574670945457725864317093722561494508070736676650853047281738213063673668939011062042372660370679496201866986479690912739522278914485312384777240470053656078717893311189770124328960903211611106736591026807755616535859217886018006131720327888186811076378900534490377261903227949790767596548493701715579298091334120463433176271468733856748546578440431012701314095785478191090006392931443822636978269688399155648369041516207158442418479703951782253106312989663270684876978332779448376785588814124920576937424160929484436419655917594845102248672874908992365752940182449183366831945490393558884253091199606416103299612442870934486254201595086421163306377269126148896717376058479743832830089272312743225935650317018876615226466339481796561057543323376619155829132957564435401934642106316810567721834520663568579014884310421527042060259536541751479575923466429726041358378518222431837673508003794382389136793415893352793710733558000721166779495503781174669451304860917070968759211215997086188740511826556766689)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [68942299779345924301989067845582859999799973686267157960102085801375430194397487678711996237774645315177807750991980896769,20908427133701589586433120747462219864913518100131689495132263753591320746522697615697685590511277246658529961518502275817995,19784816082781873857364925118647912934232802124405776909,297767842768925011777589798858937836047,5476955045451900331216673874450,309096015041242321256354727326029759657538474073632622385394388656347806006844466238394413997541959434827368319001110,81320544275502152844727529776160463549057826433204142286802776701049917924808564506073333188989208597834733036056,84326678745616196021306271386748505538865912058303889303083054135944724140696041216419692666884330274696890262042,4333295112612308055039073065625939190299,130748331338363032843182426627611339493559159179894523116297768084906205135563393471357652383053882990377673296,2967430405716394486055687212578685037158994,297767842471780714951893359481869804116,2967432401262328468137103725624361966477909,68470278517258043941038756577750304273443403718314795702364426608791383794823138044813446307009982708755578103540847059542,8359164087264713820669660704733508970266455896648845729635229672575481084903736286450087355339872809526803596318974551,309095563882538087659195621418426121216921871562270629908327918808758332892295616059545991309845965067319870926987864,81921771140855790795947443255636224422833213128221769755478788181095742098978682170312864892538327122792188846681,68258453331946227220795731708896715217551667542223891082442889752881052007016262431004311273570650037641084402796635202138,83124224943235993408626857321192364980849562593262829529280921158520233119837361693366278779711328698744539554395,83274531668533518735211784079386882550601606276392962001006187780698294497444696633747955515607953895738583392860,379096677815422200256851009759423384572782493542669446529481065841633234576634398106681990155936137734692139210400101958580019805,8415808078533438025145149863119662083532932070898534932399726750743016583423326102742564523322931394765190981107163742,81320544239665689489607736222858154143825038395701239868577721692383496588549342408786157948951826334816013492831,84326678745616196021306271386748505538865912058303889303083054135944724140696041216419692666884330274696890262112,81921771140855790795947443255636224422833213128221769755478788181095742098978682170312864892538327122792188846689,68478215562488628301861992842056763020008394363184146616113457501950335077501697581412921344853426515565675689555573973602,68477996388829160857571374740177590127252843175857084717755534700387520415661342615906874004781403912069174218553406104163,560971746417288485745224701598128477724578800750058459618150669596428388383446164156287786045925135947748684795450356142285412,564774613708450772492826961391221144720272438882510967966361904790586081877422395110439337865349831456098041456400457216926309,564772818237832415189198214619316911203592127677103076629037400169256221683054954394782624005953498835622334300629634809700966,30506001939687760614737651921855080,135575675498,40242836246231619887554211526124140,196734181878692968323995854476166865517,11317830366719516237848538103749021633304994961192515320351964635759,11107018054346282472654402926087739025891893872,199141017445507029897238936951423518152067944718961,2532094851959754264715639142209052835417671578798367614792813934989140103776152481703627365923939198555835884306184643187,4565703445800262724647241468420632999607231161985189150793526880522694358432461386688933993175527323457140037578352307183546376823,69610099755814238225431952737473037982054898883963584517025205175594933361477195081209156423081392177461810626841756672641,8497326629963096545625658562436551253717229461250228060168017925980327469043496343275200434789890961670274239111996043,69610103450203569577107657438604014184639848336722217633259109801178581341920504991461802679692485160526178111445098668692,1037271317134167058792194648734930572963528986969021980000978750730020442993001907265834959310812299080879438930585,24309206231140994731761874490338382261711119003,1037271317167763229924861711893292207172055651140846662459498493753520279507458785333537373491525461479953545667234,93547390332982419612670688378171710177963742700197,249905005610832218566351839765571740327,1327940684974769571446719932343284897372572927601888737406853904,8497326630330056324184070004294282596965563371777678458434942905778347894861167130977944108590847284006618055709926349,8416059992164680461098864757442775512700852744927051242527663713581837233171310094616146266944121970735754348989621237,334986145461851587815856669872042451959,36348613544294089948449396315563000,4391782442520866027782313832883161244666,35498353562520027586880086589658481832338427,8774372437392076608854361590377476359840385903161746504068961364900285023920739684809608268496794504984013693092209660,129500668091264433940866140060567004197765827825786978184984519756279719090971257735767562290161974616891958270,3242065417646919170447285246669892622898692903090955192714884055892235494076679202927649791]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2147424016907316085805369728993652718830012070103668684528476249373730601076350935638566041726330261189629548614516386733461999331757638378680446170618135064882148742653008335807066664685841663958961439941404494908405353491037551596223636429133495404941893524800961978165288689145503701715951934444621821661253601564746592496883802120156875926741783857495651926364714120125311076953082499022773069781001070408039524847795813438764641730233509288297305924144824570793676078453315398917739553539446931398055022695264496923064343011080654668187534856624389906585846660286367635548218116711583592864444173820969957257501419141300722683724130638976680925255013917500639021668885255125778024360602795825071744734574255980586889896532743178952461775291242748990894985898498378386301467453903295646088403724337201948740117399782144699432432471211680094164007643163663484375707457009216779828405408442558146872892483864069396185710618381861917960291148829738306842883758215681686318322807720988771856333704374620574884166719634207653048447859720907944090245978426033831094696709872188758969065651938644370725589500508062106359671610338047869113905479829161751873549005426536109235431857402411077798914002803663289362239777242055372790549539794047869525285175626120811222970557506430550738274577382727757799391562219607820271404906988965867721127685727953763498622395543620840308128930022765173720482344718471841235659069593715521362501215118902352973716096849734128442990550573355697414638008850829905401625084332265809983879891665650436008659754749589654973120760825124591831905192575004130316817893042540443318564520535600169157161861364198625424702153437794263339565114683252498172257039410959685284974983664426222580910296735950878482341810576287004162046214123192217159222258937912972663344028050284272943825076917542224291067719266938262595262248636403627478096949312806282045781738525114700339950412528080270869873635088396933013012184576294389649685729538663537232284036774473283410066389872713454799624880637446002794877899193248611407512291432151349900008259981555231689444470965184099231327481274128822457628597114695518735786402196490438055374114079137160584616210868719899350422431899325019799253403689844012332040842552556134452459702698817620691579541797371435823289780072983478160844057280365858619376731568069031175331320702701641509874701956241688370757863307592862563806962964002124128346495217951198715172530314250753600567718986469831638617325487626751462144854829461729673114309409223601987248287324308790491421393843323078982970399401315032849019113874527269104109125360873134808990919509214950784808790662833740936548013535190740366175435780268979264230288334786065765706303350183519630322345779491573837976626892644146069135314409637737895901152998663887836726672200595919099222445373655564752997693857413548505499627295027023453705703258340650508611909933622232342898561396857773028813145299587182613420978342393781231030136272873155369116510618351268286426720753378949905)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1392042666323271873430569547907344408646762985315089774296774762833107610466561351507039495739853293256604831941523357821847575045126,49963124086950419554579309988319750885388337012172359907358627246767626432645538826,309096766574868808882987651959821157211619912405887666913748350337004606367295353221730981820060969368260401713751092,20743062246510146776514276088520510601790865025674040649182760400407844325565730806181810073412575929337330438737940944364654,309096766336340467861608019450325238321380107910097438425838932186228912272205247277595821543116467357654690794939623,309096766336340467861608035751586706327599342593056162048327764328563581912206784807846776228230331718085584290424080,38803245693227757678422257218138090881066257,38803245693227757678422256947869334532695314,164185930207535926962327716571004801831701093698612345546011,13339607518417384019380496640117368364840486984166449554774,2532120709827301112722292895337066341682414713748164063987961879027010546492228780514853985805220231766032928618697565624,20743132854905250990701339175052328030363304079294632732273558830579000106444809080582808167765791218370480425784329776506367]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 62427779874203786536836436028594370609180913433731653655716326152290676586910437135650148231066636597979971994970004707202118250884467809160515087481664831678365832559138626632001528951886897387649571940913406568915607212441066067317443571069847625786754620661779751680432235268759494251259503289782700124014106127527579328949001283182344115864585299921004213107813347019588295431693291295612427433300661860153101544447293159548793041718101468292953282660454496058692951181862775163622888312542706708507640723656078479189033964790546068854138114237939741830841774038240494285393833853620569186436394002042853003920513757607547097207064720457532400027864733063101293209477402013198267071594282661796938447915239099648967089664017621364263861844322629649046496765516150483276252756397190262650150165356657546086613637967955910444873536622379603062332275661352052378867287619975018573930415755394466819093723021782928972002311890934927063418025571123907411595459207482742779871374724140837655008269598357673017305924597823778756884955422563155164730445289428176715207442387730176417304510502335010401212094957875492107226725057894065043053406389236856243895162031510118971566936410710107098473428750874187528563883142753962780885060373342413502782227665997057123017405529690940554689579275071378635965964179163255369264052258156113158187380072835263098700320123072318622779653626028819572614630065151524706855821618612740637209115286420560671249335779744662325912642718874101814999829661922069580031730150522311364378981994464167824259706943072037902574225437176485792020520628910476104110983814614497713650005483609336368988374594478392497083951729795891318129749163351053907346444248452572622087824314255265353894087423579718243022491505464375977420223689714230989706687899067565264370855375502458452261055852211652404636022960078624305264351849279729535609036922630719249561334502081179298071732356338713781771780899256158877989650452752761654121255793535874743731404294388864731310244762495726420836164775720506635655394037883758299994276185023041395911946744615052267324148473736770396309993500787431673835825127399381180603746055585791997520274940349488683199440688363268693341890496089493443384581327885147514568351813794918006088722719318708364906469095750821815283975021857351808113048045276806181022821719068942713428545270854181029382419316464897733942405597561376540653187053366465392668665355823807563401533894893017955923409599529428971474942447403214157564480133859882919278350313645609045940946206882886723191754314589902491032359988020063903014845309608088659114918994643213310677999359059905333087069732758871805036754019175329382509652451729353778574144627531663414795490034996693252245327971751451874501297744614393780052579776302983239248757272682110007113927471431524522559669666838090342762322)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4437086614293694133112160036381,1048517275145305237431838,37731538859416561018262697686807280068527845203869316214091666524446127009993562934503629996289585322439485793840,36195346386118070546886560431238908027845101602809582174581136575907887160958237776060887632666209536860920495002170356246076,124841914354394887097337562117297964074003071310042287342711572657803082706961749304780354,82973918217938468082041930563058555813979572943598930242143889502174746955950406113023721181619044260663158482518,366887698549769656111057310339451102808,37731153547164116674583611882800413052150538864503440536809248566757673013436469977531355318732745922532981450606,69691372300930018442830211557231,8589247504806682855256205168,8747283257500203065996053466134986543046357806397494325607250364300850254035248004508837176516717294339345204342007665,69691377136633296910143003404146,69691375925493147428529279969139,38313243082525698025324901408893797280098164,38313243082525698008399644209923057177962357,38313243082525767351176027209803820805760886,2562386379444690082239590019175224661402533805119231484004630141884551228987861885135226272555954795533825444325309392759,316485093675216655239190298851758810548965637062682454608754744792518725487982922653488697252297532776203184683198328,1774680563076375116232436243313586157743291236930905757118551516492919668047310727254324244726642657531042537517317310420504925022073,587020242497061264006284203940143643279281066719702538329446461076028349542511543610975619943356851686174638876031234726799226,38313243082525767351178093281168873294505851,312791306084509859617571444697994212896476118813484648249568807451499974284236496580687776113239452808884612277315452,309093609858368440517179362179638040284314184844944539840624548886412911889293962340599644508554748008293722065315785,37731153547164116274053445098351090495159138433481521534681578576826504851514261937707316164097053689623630424024,11021624479837116062845523388827502220899269944078073210357028071390,53634490523940454889968798517687938471179358710598150322150114288731031992004525285200748557593805611076673942792510286794843384340307606507789645153484554573347486104135660,25124114066730729699578182911119600160266653177176319431397203897840536651982253676258544724186885649110706562547085067350289508903004159]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 676382685237425762985982826028074467961813659098187889594631890154338314164541021146952029687021139655924076572815645334333860285625169566385340679726229753710861588547057033654621600882817512110659612901851398775451378499101771604336403443505969717900541423177451257574716095059202303982713411724769066458928314897526739911043193384838452479611427778598942586548824734455757175702616319647698183738928847670309708818793664507771366350810169800659273781553971150530270814591141878777333181447467904438109813057092323980205337121282142514533388552794892671173369451296155034196548828740393268075462929458175138457761415027864892299934770438995541323365178133417589155814805068625422960852127720743796660430237670767966521871017278337803469391683678713517747028137238364999767948574769311237360261232459119724998634229830799881701254709038765364688593766869545203205995856697042447589402328933234428061650002846980215838032717631400407261988752624419924712823237716146691177453915047536716920792767110691200949777662709629958675448340290164906896839712419885379382210042784482650666763755962877567506551217671004418810997412450327604835106259560687094198658974151668211631860222668600888191274168889971165538167895579340319098839920495623327467947759872981553016307472157040155016037855361354103839175269990024967540898458682147993069916044214338286695649215395094094547655181181473831918234979619203700335172445226277687205152027222893947512725391645583404084334244621417350231904592167008771647198712176456497344515243152220830969929979553207778041803997410849390728331041742187575887082111833619719157594443338231236624767177726904200956720932368380812665312238576176030886972897003481626809825700739372974168210620842977164624131551584272701570339589086072136805501677053685106648204296808744953887796493148255874382471482636906473308825772067966503293690820376583782918681485091698732913701655362652245001639084179370049603930745286520028777494474568175624268202918816477788261589180516045808634448496860797106328488948970529066763194996641511375570874379450378606298137720380411298799958383384466508048453542924248969301412744117618694193965608409223354330832923915454653649885633246597130239887038458644798178480450135410043183299514446696924893592111810459515212224306985644560661161021010961425481649178725824976221827887419989564493324220613710069929140657782715731859134821681478442812935398460513032042999094839853083662313146964902273479066824686474391681843353497674286937317005755051172477106491554594721264615191745785717605474491684242685742660134674385202451533205978687000930692366061091468044909471414760334571669760599098444025480194063971628697884742373987939195237822740026488417170480025635333657814721081085803092887307210576634811170659496525604327036973521258991014123457186681661048377213284813078568150568628078064974299596)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [37731153547164116274053445098351090495159138433481521534681578576826504818843831075400292479684059988000145254560,44948355254933632840597505428597057,4824999677277701565217709146684507278263730790114003003171980166929290699069635437652559008400208718106608636618286443683767233023]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 27992511199307392116032009668046433175534275245646533316219080222792672442137108798819491649578401501576441524727761362838234581418763169822106888233350835016169058036649154142823804941382228675101967068452759443188009426595002010571497465056442049787731204310129642109708724071627034189052686667984672295691675178659213778634970817224471604432242946358919051594375532348230959644613773311374480757568639043601669977246588916958505514161169195314094119968351049969990558470630682880187323168565311229554492440315947249010999375007517416055134049391862243682677286999869128334330387770364767839347320863789477767738043657750908953876564951421511854271227062700210654931364045666446090435454283103337166079092774447421823748846714973530872515230896278097234913646157607155964060844804912150202673919835077126796206668264966613688819731677716583056247400771237082006909747180340301098450591248965157152427326976689461333204769549302243790255527813852671379332054817630051147412965559508304531649642935935766080954454800856438523092705845790352396294672264594042880509165735767160626108315208068924547488209063785514623404485824714987453329175651392346236144871449616439341626053250494643373392273421643508469345033387591534349777335682375799455452230895294461569042991780091735339262699177805035700085672847114191668058642224917216751979199406423126315952755763066075034896607580238691333023278381518024879069095083028199590770908869199378707257748986473425621508648650753189862140261916505459690308049962714783387702732983981237869555484400172584333634077199535073468910529737342218740120145769039096467578295033310042989463246835820908060666122775168117140835467513909439321539537184647964772285477028841908863385038681812154752399025714460990056610167972842014433828689565176095598722338628176064091300071240502254286846988715006904858403355809304532386543124667953734943533025902117620335421891444549205283850533717093100131301307302446665901649548091506544001614542284977514764894574179444615101465109337653445819275409387020769299196910697852597208352021088852391027989394018797396809178477592666150700415698033705051656100815837189916176498246929040323556144467968763483053028885682186852990467523354258203577175055130080146716492208189770161861410944251190027782925725879303793592006899519133088427038316999696160204668185828684038606510288979857971085466234934160651867494142603132609817866639607353132300216125534131987427674892379425904096468772095490041995889852507795128779550472732201490991108740389117906431196093595241388137770396316628089151697476961047693937261111364961860070564814123661628086732553377899398463906160741349065571488821320965095213765786378797511656612084655919475356429218603615680363923612972879272)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4605853704487807162360039684857310851459855765805849796714059884866516701519022338162966681935519950959651333,570911791224741243513593725497485831,4763516263893156698679374551445163981152242870908049945421878444749005002828264788727833026866214340573214731696499222249665047052,3644650234838800511252675734293,4605889540951162282153592926458313202193859802475083433534102718712639240361759586219068914977024057016429338,993231446619751845880358378188631991999678004140287313015023205863315838869935820199653347590449286797007888952093,36348583901434321127275546935307039,5449914949593446020860059475467725743961220691652988764265814611519834569097291436876398789541496482525457185,5890266683863539751089337087365726436594161169573298740023431668682123761306280520025842351738640614343944994,6770970152403727211547892311161727821860042125413918691538665783006702145724258686324729476132928877980920612,40891843652658051479112226904386348,4565696008920613834350503259373143990968853162092418977895921113258315840517638199254159946159832052572951252790624705081445034800,2532094851959754264715639142209052835417671578798367614792815943759876916354360052898690524959015696032113890651359259442,297767842768925011777589796659914582836,8497327081323677926893024589673341575273418986416286332184949926901682292714899922698101708892134941884592090035366711,1037271317149845271987439278208832668927508096915873498481621297474320366699748450364096085928478441533780688743224,2532094851959754264715639142209052835417671578798367614796108961988445348606231490471201141554586313897858951152949898042,70296009876374178529815910443016342910565728408061312929315732365488794795124142952061828037433800331960824600559525931859,169926009055267282424221825867583986300858905178244935683135473346813228636340179354184987813121757372012354321619360121371077462,4991675296497185677257281940387,169926009055267282424221825867583986300858905178244935683577319929198014512598657389139549741190791453110859522978108852035234729,4605853704487807186808450593846451000358781747035408178402142583816267694685831833422065598479249818792340434,4763516015755054150511355645685501419207851105681691982896119720843672715570509511477370854108452526388915878500697642457121270744,1037271317134167058792194648734930572963528986969021980000978750730020442993001907265834959310812299080879438932953,8139014636096281776402663274127532254324179693621637758635816870770048711105109225748384988546752382684714981568654298,309093609858368440517045793726691019948446237646285109227638665009750599293392214723336721477461043169538237517638621,169926009055267282424221825867583986300858905178244935683687747870747065365791387463624073911510867254536596968476371500583201758,169926009055267282424221825867583986300858905178244935683687747870746663533197613482935982148430009196665585707860709239616023519,1392033866180749577619225197507248015776636151220182513116245245517386228757172443282054639307723154630061808362056204896405672799200,20742921027254306936550515852976560827741565573516227500450164532994361474398661681368206297427882335712162658292994087693281,20742921027254306936550515852976560827741565573516227500382748211280911740680554669584634687074868468265296874277056781855714,2532094851959754264715639142209052835417671578798367614792814135954577118047409038306885152533338784729948980898072472547,309093609858368440517045793726691019948446237646285109227638861169179830127149747714911703313963374173067239137324004,20742921027254306936550515852976560827741565573516227500450164536610389026523390565804845549656655273637389309584969786567653,20742921027254306936550515852976560827741565573516227500450167828021238194967461203335987277273587684412876418000695184174054,1067908091873943698161246605736002971772110036961368685843250280557779289238555204863719543608798638919188979231719,8248601465830003921711847761804523121533569495970778068698144681406302826469171938307286658572151639655981323139525608,8139963673200166570543226427213501494348283983181284518964800193055616562624525387338022614522612281457445358251650025,10147000115141112476639020669046399798712585789469628505680396554584252619326508323803796786311033888589327338,37731153547164116274053441617027712396050566118931287747514509420065897232318084356725794117212745448403618606059,5648980702977209776866864620951375210738539692066526865174979799256448979502206776354759366699643584718283986152510827501,82973918217938468082041930562755013799569302776267764319202714673011870887348509312828125492597340466099844656110,1013791469146576943437305577126275749818286397122790284989995710133455491060457683063394897355845958221476753681391,993532060070346896533528231705021027139182091506547577958473739107671961804822903533738401921177912470133329210352,20742921027254306936550515852976560827741565573516227500436684559660786154501328173824696482091063763500892372052442282568689,8664785307026502125145344225925310851641972102299957296646233624985710774076175719791188556545552002216406326987303922,8664786058560159969745847914744234375912494754477660134552826754184343433821790868874013805431589566033797519562091507,10293784026564477053382113206345733362923565948776398497599602240305015683396171351520277973710081932528823284,309093609858368440517045793726691019948446237646285109228442379231166633285601854920039541938731604597112023623511029,10000216203717747899895928131747066234501605630162858513761190868863489555256845296087315598911985844649831414,20742921027254306936550515852976560827741565573516227500409724616609589507045427989892718540824116815097932976300247096601591,67572543208079392126664277083724447041074640999327783046787208668739677216938782685258147499040799050820569359832297090041,8664786058560128612771977199451944874199026724752486583316683900969073822894856258415513805209052608451050298753002490,8248601465830003921712181509778885763733943718112367061216051353987921053464508833324189282066629094511849981274598395,8664786058560177887703785337177918835450739302031885107716804631380622633734598579208983246719152613053743692419017724,309093609858368440517045793726691019948446237646285109227638419798481939577517469812919467326967217834629525187701757,2532094851959754264715639142209052835417671578798367614801045475464249537501372051310780065765304483501512570416694143998,70981927391724830472157986117633660850525126234543225935892764861927794662489662659851706453787788043518252892928119778303]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 229598265554916694615638150505218554605993461547620378976708225864221768814473823164112464281029296451079854543650107121134680580799684858133271915080525303576409115276842130005928013694621123097344351446672958757511897362592827024562773752724481087968115711987658335719289574135095535611245594547887447790626776674797373680816071981871404440646129920783007206769368890723891296106695989636209749397654305944590521236569379908994849084242182738922557402249021023049432571162029242089731260152392966593104070016843980196463865144714623011737192776932693731247114585894475920265730707559057648255828304660517717193665401001346994062156029065922422471590360215901889548976500473323973620102674077043399039537819161702051717644060250495297669125324991637469323259402301544641289832243394739180609487252490235627987535869100041015967229629756244784155345948033010528143847773051513632039116112354667220007048321247502383368355906445392020385995607869723086128552870077992002599214675849797905745496827679727508927790503468283174770622325734672272182964558671172421580261356747567184684953121462457694863110457770129650991079815010215232722721212886405228501986122042782253852252523142190996347682286763769544525476163179794166719520621989323516146168992599601710186986750442888071398366520498698268114264073911970946700575362793485040814274916721364046798136307560644129314438653538510207191797737998664762866468407725188753944755893649569920339362432818831348415166575670624242653195102069932382654687642591187193739482463905629715683271344670754064004325747814285692993125987047329570417164671438388955350720825145007445155163513878434674300294063293283100515799107295683461880458543486670534517577661458492710980133783936929129584255041341055074011027554807537491176262209746747384802025259000472326630777106818477408199173998996435325963429760645639620855976136879305747670480681211332306734842930030596157782913972773930130071802137187980500868681733069769580594610121456362145779623429033229652322765588293646733785955051297062389105940319736923790224604358301528183612035903217147391118038202424756716004681474909980648576243278995640850212410567567688209433334762727105037776642537757295244954774611011203389731730654637886350107818690784210776891185093235808354501823690491471769579077819450006598773148182661501149388997910472321433560220238570880811046763818345755997311141964776907464479227063524499528659058301854078368203744177266899102196060012686147091419615250994481298268836088328130453153546321831317423946174940290971008987973062256455964491391875154957207007850520324739663813086677330845938201603281642972743616558124314547294474692205016570149951933047456724323337014057797398571774581265302786121383920061977148513854080032779702860868913183757793788611489314853531839880483182669903393098262778715648358256037501751899534996075106533362908710722213339983617776805396217740655556095751764830638238139810691022588694136586362651795721107037700596067919090796321433506255977044162284778480775192085687425018560873135718612843698313083434141941983541978397889653438054878327768439349939164413)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2532094851959754264715639142209052835417671578798367614792817550697927169693779595191781741312615898348349455152669895681,8139014636096281776402663274127532254324179693621637758635816870770048709633232814738773615103100233480334014175882243,2532094851959754264715639142209052835417671578798367614796108961988475281621756428090219054778175178070213198784361507844,8139014636096281776402663274127532254324179693621637758635816870770048709633232814738773615101890864848789623424527365,570245937188548575606727907071584703497831073297597960165157831754465664360069874282834948399989327662129673234244244456188935,20742921027254306936550515852976560827741565573516227500450167828021360779643491894246778612222074124568845789973379245255690,10293784026564477053382113206345733362923565948776398497599602240305015683396171351520277973710081932528823307,8140245948789919103878046998213188250666757583004599553378201952565914334510913856237341942142561291453319805067701262,69610099754611784423051750124793623916498758325947235051984145401792800384052704060350476900027978290288809050889405967389,69610099755814385022782392035310047104013021663629671314748034059986048063275274991163171369478373531763559088634713975840,68036541233048133513872176155052706384601458450652629686809004964428340101999190140840826126023138192752061473955227216929,316485093418340325290290624416160773818866128440950728126501205303866012039654046621486874229541014910970316625914925,8497326629944744071739726325208478590098546994471339092559265623360383994846664398494700675122544172946506103868468399,8664553383749368043566423683937416711031844698896887502242361538584689562330632296038025864109472508373433821163531440,4717485366536251560069135878956563506162519630797523153034891136819196833638303987308511757103663090730104944989603120500359408817,20742921027254306936550515852976560827741565573516227500382761375518335675515473080615948660737862048150410896791130582658226,121244073073700176499067184837479491210898193864781166139529199934486796737052712426715495498965522145295314101,980154761518867142467469750225708963431250203707965787974925009733824499018097680386447465522813796585380201475583]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1065489386402079394864204516701090890078518365141364956683903707803610223476478378446636616881081548655191059698994450712497147986137936635751881090846778713292696035248515979670501119616700178296884087708054596791343908181257461991370938205184210062101618060124869915091269731289511230966114024784708326494989056860236512104233561827544822390514421772630348064004444024133044420020487025060856296322523674450352257648871535497980217097653662692844849166306783018709157840442229969108926125353553828650995939076992972520427334125714792171078123778828821122075795715080152571556193611946914556285078423996098548137217907335709235379849901181149921582113288275084226850680060169455110338118056831876001420106943381275313825790586397233696088345415108712057982116071968920850512277542825792513547222876806106101229204427774790665172908242652879720837792955034166313279354711490612570055159814282315721670569438507200424914174406813611815916754570195044078990656754203807065669829445921699284063032223858632787502620451637249695784837205024386238958366584520191362357047034309967735531395282461192817604036129879433556419112109186505194847832512356322505075349068552503176566834634933083590187998042687437123081626636625925460065268628200505525047437475156430846771312136408142697954389593646992341283571448573220134231245212479294835086864527513422279929916400174177078117805410391451781565440383622558162218268608461787229843931420218310217905181095291622205786424747639694750182534834457223667791576937114136667415134594460035771336905711857897996137407269693894670634668569827617468799896554972708069226506638880416592891897421664109355383280177056743227186685494857392262535267295466605181892859159688622968230312573604823021908393877843937514223871206511438883666203099097056238291449403595464662928304074211016616825023498445761880698718414288424554127790647782296178230131421278455909009280630663078243432152908617019599176876724726610253338767071408901962663286333803697764076607790930631087664731869092464018082200002480237966607783723593403223874289569019386708705313433230130972956503021897345399865465641554810580117931426340501233218821775692420840810517861023743374344450831900603805011653246798340830102780161440599265313640898934429956987575138309821104295567969654059179848995174258782161863310380928987853463835886145880244416949346313060746934945727509110047784516295402771403935336857235419914453676208884431160311917772110969415870972876180823068156695913356832388486759284139476129221120544830179329258031745012477062757928544785270791912689460840055699184194548316354778079350542692488043796856450343483492740626961350022542635360245183523444863696334259686298955979941907850789071840003548905331836062046610891246695232813431401985643973334463876810550791397844492188455493550674127991820971878682822279641489525288153418617541295267260242504552852348984779204739477903804244572311020071670828634611872231045229847223496867744066)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [562238001036109272749028229967172628582277389152814265303529136505815511051532902034707351837851271671703]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 408 s15 11776 (Replay.Compact.unpack 408 11776 54218641787903936263508043575291342010927714925282407880849981834654394657363684225284726634376187878835036935432559696444997175078147272737470504494652337005714950906008304175492246502968306137053156699434841579527504659038195128469635889475555710223007903811624751193300361316952674744600918159984972234219694326308475785215767519195999213254747098810284352737669755211735816364633620850543688910252903383761309617583362486470097777003828609267221332426765971793217440176040189503195628772366778543167333210332436448258309484028967394218668620921890338000214245060987367236758231992073512968082409479125722505333234345095488912261553063595300692560054791278146923003809835597606498215425557514355410646665049180630882220343463869601818314811087093650956391685272096660804602881621344011703189366252101449827505967977920356304638626826447036695738106161693971287838076422887872967318627871201957582767078473206090180766850939846796364752007807145108375278919075215339681303168235644300361333919736579459119385677704577714411429616104697923439127498420971959232029881026792074558856875502390284912271873632862715014363146320183672096080651082696997654052475027767292965215635919110178221252830342754313008032300173143294973107894062925460027463249332141279620028355606298289590769533849724865632525538336190219943880973115619667248690745769166262587840636679491331469844330935568786615006542721145698784627422443611451170261738778554135167957690368239213159878299459557340028118818712636400561556696223199784236645004243591137826195243715901912594673229691012196257702086962899130460399084010551873615163050493777991040399597294898079634535480542868119002078092819190336316187251854437190937699902711262522396041161927060292588352629225016524511534503669402877171421061399322898871256658257083163154021346666456936842425663650572377371261555593844145473543150556753372493721755647444832842289259320908238620210226718658022075731827737812422440050617781010147306973627421538333581865433690595635452443159330250340640585154773631835932839752304055407150436897114408111714277743849084048133937100195888446802665502785628952613182444451226851729475716474314450062932270539614811688918975446958018204868894396129139495094339231917873359653799941361051933740117367304467668531159794353506330861899286097910)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265649200513484479732155762598891753852077596488467985670344802888 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12183
  rw [show get s16 12183 = 3618503058265649200513484479732155762598891753852077596488467985670344802888 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265649200513484479732155762598891753852077596488467985670344802888)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b69 : f 69 = false)
    (b72 : f 72 = false)
    (b73 : f 73 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265649200513484479732155762598891753852077596488467985670344802888 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265649200513484479732155762598891753852077596488467985670344802888 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=138 ∨ z.val=144 ∨ z.val=146 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b26,b29,b49,b51,b61,b65,b67,b69,b72,b73,b76,b77,b78,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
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
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b72 : plus l z d 72 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b26 b29 b49 b51 b61 b65 b67 b69 b72 b73 b76 b77 b78 b86 b90 b102 b112 b113 b125
