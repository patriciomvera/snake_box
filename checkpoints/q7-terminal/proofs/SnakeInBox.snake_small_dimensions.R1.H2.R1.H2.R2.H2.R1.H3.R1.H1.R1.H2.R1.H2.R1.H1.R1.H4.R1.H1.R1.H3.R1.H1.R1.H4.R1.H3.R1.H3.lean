import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4588025)) (.fork (leaf 4522433) (leaf 46734412128261))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 4243765) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 121506572230805)) (.fork (leaf 466329117457) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 44562194537))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 123710025212121)) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (.fork (leaf 141304224768221) (leaf 123709890961621)) (.fork (leaf 4506053) (leaf 62129454243881)))) (.fork (.fork (.fork (leaf 52615184480) (leaf 118209782161559)) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)) (.fork (leaf 4325721) (leaf 107211444477955))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (.fork (leaf 140200551768223) (leaf 1188499817268455153417691201632)) (.fork (leaf 54516201) (leaf 931005867666333557036501762136)))) (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 72018749857795)) (.fork (leaf 95119232770093) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 121510599237829)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 52232641437727)) (.fork (leaf 41206341687) (leaf 139103053717661))) (.fork (.fork (leaf 434381398715) (leaf 4292977)) (.fork (leaf 57236277) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 56318661) (leaf 103915996946589)) (.fork (leaf 689) (leaf 123709890961569))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029))) (.fork (.fork (leaf 66528037642281) (leaf 54225993848)) (.fork (leaf 135804115935383) (leaf 55794309)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 440421933773) (leaf 66528440279127)) (.fork (leaf 827006209981051255051862458382) (leaf 138005018599635))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (.fork (leaf 99509627953189) (leaf 4473219)) (.fork (leaf 4538825) (leaf 120409073868827)))) (.fork (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 123709085524113) (leaf 1247920940039696207939779362936))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (.fork (leaf 57731273482311) (leaf 130307766132963)) (.fork (leaf 85222285795459) (leaf 452503003883)))) (.fork (.fork (.fork (leaf 601) (leaf 123709890928797)) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4506095) (leaf 467537224469)) (.fork (leaf 67627146567755) (leaf 460020114175))))) :=
  ⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 673) (leaf 4571533)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 44535523155985) (leaf 140204444672183)) (.fork (leaf 89618989211651) (leaf 4506029)))) (.fork (.fork (.fork (leaf 4538837) (leaf 113812943986823)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))) (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 123710025097375) (.fork (leaf 53598585) (leaf 4506097)))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 67626072629275) (leaf 99509627953203))) (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 69826438094895) (leaf 4243787)))) (.fork (.fork (.fork (leaf 4424173) (leaf 102815008776219)) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 4260137)) (.fork (leaf 58384681) (leaf 97318390046765))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796)) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 767577832769376733023948816406) (leaf 1178595087991454503742496931932)))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 435992208065)) (.fork (leaf 67627952005219) (leaf 122606218076303))) (.fork (.fork (leaf 57285435) (leaf 4407727)) (.fork (leaf 851768032564776548909739212824) (leaf 141304224686273))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167))) (.fork (.fork (leaf 124801751244899) (leaf 54352341)) (.fork (leaf 4587983) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 140204578889951) (leaf 15976165094388424707))) (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 4407775) (leaf 94018647187587))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4571523))) (.fork (.fork (leaf 4538779) (leaf 1109271653573455062324326170688)) (.fork (leaf 48453926946) (leaf 129207851573347)))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4424185) (leaf 139105067229307))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 47832447049751)) (.fork (leaf 4571585) (leaf 49796268086))))) :=
  ⟨⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 138003407790235) (leaf 1020129090227928585098253926428)) (.fork (leaf 57056031) (leaf 44964896879)))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4440533)) (.fork (leaf 4587973) (leaf 66527500754985))) (.fork (.fork (leaf 55614063) (leaf 31339772813353)) (.fork (leaf 140202833862871) (leaf 53565813))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 4325683) (leaf 123709622493337)) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 817101480593356629586108497930) (leaf 120407060602907))) (.fork (.fork (leaf 56548065) (leaf 1104319288916514748262704726078)) (.fork (leaf 4489697) (leaf 54663675))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 123709085573265)) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 1119166711812874212685653246020) (leaf 51407077454)))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 4473317)) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (.fork (leaf 623) (leaf 53205321)) (.fork (leaf 851768033450251791294590943256) (leaf 141304224751841))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 113811198697607) (leaf 44535388905489)))) (.fork (.fork (.fork (leaf 58203051) (leaf 4473239)) (.fork (leaf 457201197817) (leaf 647))) (.fork (.fork (leaf 55528894341157) (leaf 827006209980988204657079271438)) (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727))) (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 48051224604)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 4243795))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 4522451))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 50601672770)) (.fork (leaf 134706081079523) (leaf 99516339658901))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)) (.fork (leaf 139103322218653) (leaf 53008689)))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 57105189)) (.fork (leaf 131403384741935) (leaf 141304358969569))) (.fork (.fork (leaf 4407767) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 113809185431687) (leaf 443643552467))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 96214716899371) (leaf 127007083520135)))) (.fork (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 22541129293829) (leaf 132503030833297))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 4432411)) (.fork (leaf 4456905) (leaf 4342091))) (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 137997098901619)))) (.fork (.fork (.fork (leaf 70927023825015) (leaf 4391271)) (.fork (leaf 52212482138) (leaf 118208171548823))) (.fork (.fork (leaf 95117218521101) (leaf 631)) (.fork (leaf 110511187435657) (leaf 437334549187))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4506031) (leaf 4227417))) (.fork (.fork (leaf 141303956250817) (leaf 123709622509721)) (.fork (leaf 76425118900227) (leaf 128107132035209)))) (.fork (.fork (.fork (leaf 16516663028424859803) (leaf 138004481728715)) (.fork (leaf 4538777) (leaf 105015642808479))) (.fork (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504)) (.fork (leaf 114912857825423) (leaf 931005867408065628105368862776))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4473335) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 11545476112387))) (.fork (.fork (leaf 70926621089897) (leaf 119307280507029)) (.fork (leaf 458543538941) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 655) (leaf 53959077)) (.fork (leaf 473577759523) (leaf 99517816021045))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 83022322917507) (leaf 88521223397517))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56908557) (leaf 4424129)) (.fork (leaf 46734143692805) (leaf 133605897822307))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 58384761)))) (.fork (.fork (.fork (leaf 140204713140347) (leaf 4243835)) (.fork (leaf 4555201) (leaf 55530505150469))) (.fork (.fork (leaf 4506001) (leaf 57729259741193)) (.fork (leaf 101716973494325) (leaf 138003407855771))))) :=
  ⟨⟨⟨⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 121506572230797)) (.fork (leaf 4432411) (leaf 85214231748619))) (.fork (.fork (leaf 4506055) (leaf 16079778123998781467)) (.fork (leaf 136905372803273) (leaf 458812007165)))) (.fork (.fork (.fork (leaf 665) (leaf 4440461)) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (.fork (leaf 72022508199939) (leaf 1059748007188411278803332268172)) (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 123709622493385)) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 54532587))) (.fork (.fork (leaf 114912858284177) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 10 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 55401045)) (.fork (leaf 24740152582149) (leaf 4522421))) (.fork (.fork (leaf 69825364418591) (leaf 615)) (.fork (leaf 767577834835439090877182820374) (leaf 822053845287203943693542785036)))) (.fork (.fork (.fork (leaf 132507192074449) (leaf 141304358772929)) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 141302345474257) (leaf 54303183)) (.fork (leaf 4407759) (leaf 58186665))) (.fork (.fork (leaf 141304358985975) (leaf 62129453998121)) (.fork (leaf 54494462076) (leaf 4407703)))) (.fork (.fork (.fork (leaf 457066963705) (leaf 4456887)) (.fork (leaf 645) (leaf 53778831))) (.fork (.fork (leaf 29140078370853) (leaf 66528440279095)) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 57645927)) (.fork (leaf 40134925950981) (leaf 4407731))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4587977)))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 114909770817677))) (.fork (.fork (leaf 54876693) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 48934106603603))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 134705812644067) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 965653078595662189055595044870)))) (.fork (.fork (.fork (leaf 52822711) (leaf 911196408632676376074215096368)) (.fork (leaf 4522397) (leaf 57088803))) (.fork (.fork (leaf 105015105675311) (leaf 66526426865737)) (.fork (leaf 4588031) (leaf 67627146567723))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16408510665058967587) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (.fork (leaf 87420906365063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419)))) (.fork (.fork (.fork (leaf 107211175518211) (leaf 4440573)) (.fork (leaf 4587989) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 140202833862815)) (.fork (leaf 114912455172233) (leaf 4530727))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 106114751766673)) (.fork (leaf 99509896388659) (leaf 136904298930377))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289)) (.fork (leaf 16480616639220310139) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4440557) (leaf 120407194820635)) (.fork (leaf 45631544647683) (leaf 4407743))) (.fork (.fork (leaf 46843117578) (leaf 4588001)) (.fork (leaf 114908697059469) (leaf 4276521))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4260177) (leaf 58384685)) (.fork (leaf 130304007577645) (leaf 4522491))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910)) (.fork (leaf 131407277777123) (leaf 87421443301511)))) (.fork (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 4210999) (leaf 67627683438675))) (.fork (.fork (leaf 122608365592731) (leaf 141304224555201)) (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 4407799) (leaf 58383297)) (.fork (leaf 105015105904687) (leaf 66526426882133)))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (.fork (leaf 55958169) (leaf 653)) (.fork (leaf 111610833232003) (leaf 53942691))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 134705544077493)) (.fork (leaf 99513654485013) (leaf 4596271))) (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)))) (.fork (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 58384743)) (.fork (leaf 139105067163771) (leaf 95115071070253))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4596271)) (.fork (leaf 61029942616163) (leaf 4555235))) (.fork (.fork (leaf 4571537) (leaf 452368769771)) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 96218475782191) (leaf 85218258313243)) (.fork (leaf 67627280851043) (leaf 56138415))) (.fork (.fork (leaf 136901614280857) (leaf 671)) (.fork (leaf 54122937) (leaf 1143928535577245169356555534414))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 139105067180253))) (.fork (.fork (leaf 57731273269289) (leaf 455590388467)) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (.fork (leaf 4456945) (leaf 106113677910169)) (.fork (leaf 470758843163) (leaf 136903762026697))) (.fork (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)) (.fork (leaf 69826438291503) (leaf 16476099295160590435))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 44535523156043) (leaf 87421577486363)) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 4522465) (leaf 54680061)) (.fork (leaf 4301323) (leaf 58384669)))) (.fork (.fork (.fork (leaf 4407803) (leaf 4268551)) (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 110510650499207) (leaf 435857973953))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 113811198828687)))) (.fork (.fork (.fork (leaf 54335955) (leaf 4506063)) (.fork (leaf 476799378221) (leaf 141304358985919))) (.fork (.fork (leaf 70927023808625) (leaf 136904835915977)) (.fork (leaf 4522391) (leaf 55827081))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 43488321625) (leaf 85221614641283)) (.fork (leaf 440690401997) (leaf 136905641074869))) (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 4522419) (leaf 38655893521)))) (.fork (.fork (.fork (leaf 4538755) (leaf 132507191861423)) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 54431396159491) (leaf 127008828055651)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))))) :=
  ⟨⟨⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 130307497681093) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117)))) (.fork (.fork (.fork (leaf 53002939) (leaf 467805692693)) (.fork (leaf 141304358969537) (leaf 26941189365777))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1208304440598833875863278518376) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 2 4 1 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 123709890961617) (leaf 96217938927759))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 66528440164439) (leaf 4522493)))) (.fork (.fork (.fork (leaf 4235779) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (.fork (leaf 53746059) (leaf 138005152948451)) (.fork (leaf 106113677893785) (leaf 40133315338245))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4555265) (leaf 99513654485043)) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 4440517) (leaf 66528037642343))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 42414448713)) (.fork (leaf 4522461) (leaf 53401953))) (.fork (.fork (leaf 66528306044981) (leaf 4243789)) (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)) (.fork (leaf 16512158879041675419) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 131403384971311) (leaf 135804653068439)) (.fork (leaf 70926889590897) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 55990941) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 4587979))) (.fork (.fork (leaf 121506840682651) (leaf 466194883345)) (.fork (leaf 4456897) (leaf 4243813))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 18 7 (by decide)),(monoC true 28 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 58384765)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 102814874558491))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 463107498759) (leaf 4456929)) (.fork (leaf 132506252353743) (leaf 58384657))) (.fork (.fork (leaf 72020360470531) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (leaf 51272843340) (leaf 4440549)) (.fork (leaf 55417431) (leaf 4555189))) (.fork (.fork (leaf 69825364353055) (leaf 41743278143)) (.fork (leaf 767577834835439091427274178582) (leaf 1178595087880760525202285363292))))) :=
  ⟨⟨⟨⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 53188935)) (.fork (leaf 4334095) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 87421577519247) (leaf 57252663)) (.fork (leaf 141304224751857) (leaf 120406925860891)))) (.fork (.fork (.fork (leaf 119311039013061) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 54319569) (leaf 62127843418185))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 66527500509225) (leaf 54628696190)) (.fork (leaf 55810695) (leaf 4473271)))) (.fork (.fork (.fork (leaf 43354087511) (leaf 440556167885)) (.fork (leaf 29140078338053) (leaf 66528440148023))) (.fork (.fork (leaf 139104933028021) (leaf 123708011454621)) (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 4505987) (leaf 133606166782051))) (.fork (.fork (leaf 54893079) (leaf 132506252353681)) (.fork (leaf 137997233119339) (leaf 4211027)))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)) (.fork (leaf 4243797) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 50467438656)) (.fork (leaf 128108474425541) (leaf 116008879808643))))) :=
  ⟨⟨⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 4407687) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 26941189365801)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (.fork (leaf 679) (leaf 34638307647519)) (.fork (leaf 96216999387271) (leaf 54155709))))) :=
  ⟨⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 136905775440055)) (.fork (leaf 475188568873) (leaf 4571565))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 53689057392)))) (.fork (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 4555249) (leaf 123708011454623)) (.fork (leaf 132504104607917) (leaf 123709622395033))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4424137)) (.fork (leaf 16476112489837125755) (leaf 4309323))) (.fork (.fork (leaf 102814740275227) (leaf 56695539)) (.fork (leaf 127008962797667) (leaf 54712833)))) (.fork (.fork (.fork (leaf 4309289) (leaf 137997233135739)) (.fork (leaf 95118829920301) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 53385567))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 141303956250849)) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952)) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (.fork (leaf 478275953455) (leaf 7147429601283)) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4506059) (leaf 70926084202577)) (.fork (leaf 140203773255855) (leaf 88521223397525)))) (.fork (.fork (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264)) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 1148880900271092483464258715728) (leaf 4473337))))) :=
  ⟨⟨⟨⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58384753) (leaf 139105067032699)) (.fork (leaf 4358523) (leaf 124807791796355))) (.fork (.fork (leaf 50064736314) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 109411541508227)) (.fork (leaf 911196409186092210183895384112) (leaf 4440477))) (.fork (.fork (leaf 57072417) (leaf 1163730740281207899548793618518)) (.fork (leaf 56154801) (leaf 45099130993))))) :=
  ⟨⟨⟨⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4538765) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 140204444672215))) (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)))) (.fork (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 5218508) (leaf 140202833862863))) (.fork (.fork (leaf 4489713) (leaf 123705863954585)) (.fork (leaf 67626072694811) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 107212249784323) (leaf 61029808201775)) (.fork (leaf 1218209169838954549289179250796) (leaf 87421577420827))) (.fork (.fork (leaf 127008827564131) (leaf 46574649350)) (.fork (leaf 4538849) (leaf 4227369)))) (.fork (.fork (.fork (leaf 4325753) (leaf 58384671)) (.fork (leaf 4440571) (leaf 4555237))) (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 1178586625400023222798062420060) (leaf 67627817787491))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 106115691323567) (leaf 141304224686305)) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 85221748859011) (leaf 30239724216359))) (.fork (.fork (leaf 69826975031351) (leaf 139104664461493)) (.fork (leaf 123708011454617) (leaf 577))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4407755)) (.fork (leaf 4522395) (leaf 56875785))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 138005018534011))) (.fork (.fork (leaf 125908377215173) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 4260209))))) :=
  ⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 62125695688749)) (.fork (leaf 86322064891931) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 69823216607263)))) (.fork (.fork (.fork (leaf 141302345474265) (leaf 443777786579)) (.fork (leaf 123710025113807) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 66528037642313) (.fork (leaf 119311441272983) (leaf 643)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53762445) (leaf 54429248413699)) (.fork (leaf 138005287166179) (leaf 123705863938201))) (.fork (.fork (leaf 57629541) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 4506057)))) (.fork (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (.fork (leaf 54843921) (leaf 132506252353737)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))))) :=
  ⟨⟨⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 62129454243913))) (.fork (.fork (leaf 135805726941411) (leaf 118207768879239)) (.fork (leaf 633) (leaf 437468783299)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4571567))) (.fork (.fork (leaf 4276569) (leaf 141303419248833)) (.fork (leaf 99517815234611) (leaf 119311441666201))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (.fork (leaf 132507057823917) (leaf 87421711769627)) (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)))) (.fork (.fork (.fork (leaf 54499815) (leaf 123709085573321)) (.fork (leaf 931005867666333557036501762104) (leaf 4555255))) (.fork (.fork (leaf 127005338427527) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 135804116066455))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 458677773053) (leaf 106115288703129)) (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 53975463) (leaf 4473333)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 4506065) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 4555257) (leaf 58384767)))))) :=
  ⟨⟨⟨⟨(incC true 18 37 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4588025)) (.fork (leaf 4522433) (leaf 46734412128261))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 4243765) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 121506572230805)) (.fork (leaf 466329117457) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 44562194537))))) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 123710025212121)) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (.fork (leaf 141304224768221) (leaf 123709890961621)) (.fork (leaf 4506053) (leaf 62129454243881)))) (.fork (.fork (.fork (leaf 52615184480) (leaf 118209782161559)) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)) (.fork (leaf 4325721) (leaf 107211444477955)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (.fork (leaf 140200551768223) (leaf 1188499817268455153417691201632)) (.fork (leaf 54516201) (leaf 931005867666333557036501762136)))) (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 72018749857795)) (.fork (leaf 95119232770093) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 121510599237829)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 52232641437727)) (.fork (leaf 41206341687) (leaf 139103053717661))) (.fork (.fork (leaf 434381398715) (leaf 4292977)) (.fork (leaf 57236277) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 56318661) (leaf 103915996946589)) (.fork (leaf 689) (leaf 123709890961569))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029))) (.fork (.fork (leaf 66528037642281) (leaf 54225993848)) (.fork (leaf 135804115935383) (leaf 55794309)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 440421933773) (leaf 66528440279127)) (.fork (leaf 827006209981051255051862458382) (leaf 138005018599635))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (.fork (leaf 99509627953189) (leaf 4473219)) (.fork (leaf 4538825) (leaf 120409073868827)))) (.fork (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 123709085524113) (leaf 1247920940039696207939779362936)))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (.fork (leaf 57731273482311) (leaf 130307766132963)) (.fork (leaf 85222285795459) (leaf 452503003883)))) (.fork (.fork (.fork (leaf 601) (leaf 123709890928797)) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4506095) (leaf 467537224469)) (.fork (leaf 67627146567755) (leaf 460020114175))))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 4571533)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 44535523155985) (leaf 140204444672183)) (.fork (leaf 89618989211651) (leaf 4506029)))) (.fork (.fork (.fork (leaf 4538837) (leaf 113812943986823)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))) (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 123710025097375) (.fork (leaf 53598585) (leaf 4506097))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 67626072629275) (leaf 99509627953203))) (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 69826438094895) (leaf 4243787)))) (.fork (.fork (.fork (leaf 4424173) (leaf 102815008776219)) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 4260137)) (.fork (leaf 58384681) (leaf 97318390046765))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796)) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 767577832769376733023948816406) (leaf 1178595087991454503742496931932)))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 435992208065)) (.fork (leaf 67627952005219) (leaf 122606218076303))) (.fork (.fork (leaf 57285435) (leaf 4407727)) (.fork (leaf 851768032564776548909739212824) (leaf 141304224686273)))))) (.fork (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167))) (.fork (.fork (leaf 124801751244899) (leaf 54352341)) (.fork (leaf 4587983) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 140204578889951) (leaf 15976165094388424707))) (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 4407775) (leaf 94018647187587))))) (.fork (.fork (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4571523))) (.fork (.fork (leaf 4538779) (leaf 1109271653573455062324326170688)) (.fork (leaf 48453926946) (leaf 129207851573347)))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4424185) (leaf 139105067229307))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 47832447049751)) (.fork (leaf 4571585) (leaf 49796268086))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 138003407790235) (leaf 1020129090227928585098253926428)) (.fork (leaf 57056031) (leaf 44964896879)))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4440533)) (.fork (leaf 4587973) (leaf 66527500754985))) (.fork (.fork (leaf 55614063) (leaf 31339772813353)) (.fork (leaf 140202833862871) (leaf 53565813))))) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 4325683) (leaf 123709622493337)) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 817101480593356629586108497930) (leaf 120407060602907))) (.fork (.fork (leaf 56548065) (leaf 1104319288916514748262704726078)) (.fork (leaf 4489697) (leaf 54663675)))))) (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 123709085573265)) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 1119166711812874212685653246020) (leaf 51407077454)))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 4473317)) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (.fork (leaf 623) (leaf 53205321)) (.fork (leaf 851768033450251791294590943256) (leaf 141304224751841))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 113811198697607) (leaf 44535388905489)))) (.fork (.fork (.fork (leaf 58203051) (leaf 4473239)) (.fork (leaf 457201197817) (leaf 647))) (.fork (.fork (leaf 55528894341157) (leaf 827006209980988204657079271438)) (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727))) (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 48051224604)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 4243795))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 4522451))))) (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 50601672770)) (.fork (leaf 134706081079523) (leaf 99516339658901))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)) (.fork (leaf 139103322218653) (leaf 53008689)))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 57105189)) (.fork (leaf 131403384741935) (leaf 141304358969569))) (.fork (.fork (leaf 4407767) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573)))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 113809185431687) (leaf 443643552467))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 96214716899371) (leaf 127007083520135)))) (.fork (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 22541129293829) (leaf 132503030833297))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 4432411)) (.fork (leaf 4456905) (leaf 4342091))) (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 137997098901619)))) (.fork (.fork (.fork (leaf 70927023825015) (leaf 4391271)) (.fork (leaf 52212482138) (leaf 118208171548823))) (.fork (.fork (leaf 95117218521101) (leaf 631)) (.fork (leaf 110511187435657) (leaf 437334549187))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4506031) (leaf 4227417))) (.fork (.fork (leaf 141303956250817) (leaf 123709622509721)) (.fork (leaf 76425118900227) (leaf 128107132035209)))) (.fork (.fork (.fork (leaf 16516663028424859803) (leaf 138004481728715)) (.fork (leaf 4538777) (leaf 105015642808479))) (.fork (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504)) (.fork (leaf 114912857825423) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (.fork (leaf 4473335) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 11545476112387))) (.fork (.fork (leaf 70926621089897) (leaf 119307280507029)) (.fork (leaf 458543538941) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 655) (leaf 53959077)) (.fork (leaf 473577759523) (leaf 99517816021045))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 83022322917507) (leaf 88521223397517)))))) (.fork (.fork (.fork (.fork (.fork (leaf 56908557) (leaf 4424129)) (.fork (leaf 46734143692805) (leaf 133605897822307))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 58384761)))) (.fork (.fork (.fork (leaf 140204713140347) (leaf 4243835)) (.fork (leaf 4555201) (leaf 55530505150469))) (.fork (.fork (leaf 4506001) (leaf 57729259741193)) (.fork (leaf 101716973494325) (leaf 138003407855771))))) (.fork (.fork (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 121506572230797)) (.fork (leaf 4432411) (leaf 85214231748619))) (.fork (.fork (leaf 4506055) (leaf 16079778123998781467)) (.fork (leaf 136905372803273) (leaf 458812007165)))) (.fork (.fork (.fork (leaf 665) (leaf 4440461)) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (.fork (leaf 72022508199939) (leaf 1059748007188411278803332268172)) (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 123709622493385)) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 54532587))) (.fork (.fork (leaf 114912858284177) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 55401045)) (.fork (leaf 24740152582149) (leaf 4522421))) (.fork (.fork (leaf 69825364418591) (leaf 615)) (.fork (leaf 767577834835439090877182820374) (leaf 822053845287203943693542785036)))) (.fork (.fork (.fork (leaf 132507192074449) (leaf 141304358772929)) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110)))))) (.fork (.fork (.fork (.fork (.fork (leaf 141302345474257) (leaf 54303183)) (.fork (leaf 4407759) (leaf 58186665))) (.fork (.fork (leaf 141304358985975) (leaf 62129453998121)) (.fork (leaf 54494462076) (leaf 4407703)))) (.fork (.fork (.fork (leaf 457066963705) (leaf 4456887)) (.fork (leaf 645) (leaf 53778831))) (.fork (.fork (leaf 29140078370853) (leaf 66528440279095)) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))))) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 57645927)) (.fork (leaf 40134925950981) (leaf 4407731))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4587977)))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 114909770817677))) (.fork (.fork (leaf 54876693) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 48934106603603))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 134705812644067) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 965653078595662189055595044870)))) (.fork (.fork (.fork (leaf 52822711) (leaf 911196408632676376074215096368)) (.fork (leaf 4522397) (leaf 57088803))) (.fork (.fork (leaf 105015105675311) (leaf 66526426865737)) (.fork (leaf 4588031) (leaf 67627146567723))))) (.fork (.fork (.fork (.fork (leaf 16408510665058967587) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (.fork (leaf 87420906365063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419)))) (.fork (.fork (.fork (leaf 107211175518211) (leaf 4440573)) (.fork (leaf 4587989) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 140202833862815)) (.fork (leaf 114912455172233) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 106114751766673)) (.fork (leaf 99509896388659) (leaf 136904298930377))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289)) (.fork (leaf 16480616639220310139) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4440557) (leaf 120407194820635)) (.fork (leaf 45631544647683) (leaf 4407743))) (.fork (.fork (leaf 46843117578) (leaf 4588001)) (.fork (leaf 114908697059469) (leaf 4276521))))) (.fork (.fork (.fork (.fork (leaf 4260177) (leaf 58384685)) (.fork (leaf 130304007577645) (leaf 4522491))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910)) (.fork (leaf 131407277777123) (leaf 87421443301511)))) (.fork (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 4210999) (leaf 67627683438675))) (.fork (.fork (leaf 122608365592731) (leaf 141304224555201)) (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 4407799) (leaf 58383297)) (.fork (leaf 105015105904687) (leaf 66526426882133)))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (.fork (leaf 55958169) (leaf 653)) (.fork (leaf 111610833232003) (leaf 53942691))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 134705544077493)) (.fork (leaf 99513654485013) (leaf 4596271))) (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)))) (.fork (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 58384743)) (.fork (leaf 139105067163771) (leaf 95115071070253)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4596271)) (.fork (leaf 61029942616163) (leaf 4555235))) (.fork (.fork (leaf 4571537) (leaf 452368769771)) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 96218475782191) (leaf 85218258313243)) (.fork (leaf 67627280851043) (leaf 56138415))) (.fork (.fork (leaf 136901614280857) (leaf 671)) (.fork (leaf 54122937) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 139105067180253))) (.fork (.fork (leaf 57731273269289) (leaf 455590388467)) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (.fork (leaf 4456945) (leaf 106113677910169)) (.fork (leaf 470758843163) (leaf 136903762026697))) (.fork (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)) (.fork (leaf 69826438291503) (leaf 16476099295160590435))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535523156043) (leaf 87421577486363)) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 4522465) (leaf 54680061)) (.fork (leaf 4301323) (leaf 58384669)))) (.fork (.fork (.fork (leaf 4407803) (leaf 4268551)) (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 110510650499207) (leaf 435857973953))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 113811198828687)))) (.fork (.fork (.fork (leaf 54335955) (leaf 4506063)) (.fork (leaf 476799378221) (leaf 141304358985919))) (.fork (.fork (leaf 70927023808625) (leaf 136904835915977)) (.fork (leaf 4522391) (leaf 55827081)))))) (.fork (.fork (.fork (.fork (.fork (leaf 43488321625) (leaf 85221614641283)) (.fork (leaf 440690401997) (leaf 136905641074869))) (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 4522419) (leaf 38655893521)))) (.fork (.fork (.fork (leaf 4538755) (leaf 132507191861423)) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 54431396159491) (leaf 127008828055651)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 130307497681093) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117)))) (.fork (.fork (.fork (leaf 53002939) (leaf 467805692693)) (.fork (leaf 141304358969537) (leaf 26941189365777))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1208304440598833875863278518376) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 123709890961617) (leaf 96217938927759))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 66528440164439) (leaf 4522493)))) (.fork (.fork (.fork (leaf 4235779) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (.fork (leaf 53746059) (leaf 138005152948451)) (.fork (leaf 106113677893785) (leaf 40133315338245))))) (.fork (.fork (.fork (.fork (leaf 4555265) (leaf 99513654485043)) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 4440517) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 42414448713)) (.fork (leaf 4522461) (leaf 53401953))) (.fork (.fork (leaf 66528306044981) (leaf 4243789)) (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)) (.fork (leaf 16512158879041675419) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 131403384971311) (leaf 135804653068439)) (.fork (leaf 70926889590897) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 55990941) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 4587979))) (.fork (.fork (leaf 121506840682651) (leaf 466194883345)) (.fork (leaf 4456897) (leaf 4243813))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 58384765)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 102814874558491))))) (.fork (.fork (.fork (.fork (leaf 463107498759) (leaf 4456929)) (.fork (leaf 132506252353743) (leaf 58384657))) (.fork (.fork (leaf 72020360470531) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (leaf 51272843340) (leaf 4440549)) (.fork (leaf 55417431) (leaf 4555189))) (.fork (.fork (leaf 69825364353055) (leaf 41743278143)) (.fork (leaf 767577834835439091427274178582) (leaf 1178595087880760525202285363292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 53188935)) (.fork (leaf 4334095) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 87421577519247) (leaf 57252663)) (.fork (leaf 141304224751857) (leaf 120406925860891)))) (.fork (.fork (.fork (leaf 119311039013061) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 54319569) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 66527500509225) (leaf 54628696190)) (.fork (leaf 55810695) (leaf 4473271)))) (.fork (.fork (.fork (leaf 43354087511) (leaf 440556167885)) (.fork (leaf 29140078338053) (leaf 66528440148023))) (.fork (.fork (leaf 139104933028021) (leaf 123708011454621)) (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 4505987) (leaf 133606166782051))) (.fork (.fork (leaf 54893079) (leaf 132506252353681)) (.fork (leaf 137997233119339) (leaf 4211027)))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)) (.fork (leaf 4243797) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 50467438656)) (.fork (leaf 128108474425541) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 4407687) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 26941189365801)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (.fork (leaf 679) (leaf 34638307647519)) (.fork (leaf 96216999387271) (leaf 54155709)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 136905775440055)) (.fork (leaf 475188568873) (leaf 4571565))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 53689057392)))) (.fork (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 4555249) (leaf 123708011454623)) (.fork (leaf 132504104607917) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4424137)) (.fork (leaf 16476112489837125755) (leaf 4309323))) (.fork (.fork (leaf 102814740275227) (leaf 56695539)) (.fork (leaf 127008962797667) (leaf 54712833)))) (.fork (.fork (.fork (leaf 4309289) (leaf 137997233135739)) (.fork (leaf 95118829920301) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 53385567))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 141303956250849)) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952)) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (.fork (leaf 478275953455) (leaf 7147429601283)) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4506059) (leaf 70926084202577)) (.fork (leaf 140203773255855) (leaf 88521223397525)))) (.fork (.fork (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264)) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 1148880900271092483464258715728) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384753) (leaf 139105067032699)) (.fork (leaf 4358523) (leaf 124807791796355))) (.fork (.fork (leaf 50064736314) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 109411541508227)) (.fork (leaf 911196409186092210183895384112) (leaf 4440477))) (.fork (.fork (leaf 57072417) (leaf 1163730740281207899548793618518)) (.fork (leaf 56154801) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (leaf 4538765) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 140204444672215))) (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)))) (.fork (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 5218508) (leaf 140202833862863))) (.fork (.fork (leaf 4489713) (leaf 123705863954585)) (.fork (leaf 67626072694811) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107212249784323) (leaf 61029808201775)) (.fork (leaf 1218209169838954549289179250796) (leaf 87421577420827))) (.fork (.fork (leaf 127008827564131) (leaf 46574649350)) (.fork (leaf 4538849) (leaf 4227369)))) (.fork (.fork (.fork (leaf 4325753) (leaf 58384671)) (.fork (leaf 4440571) (leaf 4555237))) (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 1178586625400023222798062420060) (leaf 67627817787491))))) (.fork (.fork (.fork (.fork (leaf 106115691323567) (leaf 141304224686305)) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 85221748859011) (leaf 30239724216359))) (.fork (.fork (leaf 69826975031351) (leaf 139104664461493)) (.fork (leaf 123708011454617) (leaf 577)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4407755)) (.fork (leaf 4522395) (leaf 56875785))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 138005018534011))) (.fork (.fork (leaf 125908377215173) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 4260209))))) (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 62125695688749)) (.fork (leaf 86322064891931) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 69823216607263)))) (.fork (.fork (.fork (leaf 141302345474265) (leaf 443777786579)) (.fork (leaf 123710025113807) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 66528037642313) (.fork (leaf 119311441272983) (leaf 643)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53762445) (leaf 54429248413699)) (.fork (leaf 138005287166179) (leaf 123705863938201))) (.fork (.fork (leaf 57629541) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 4506057)))) (.fork (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (.fork (leaf 54843921) (leaf 132506252353737)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 62129454243913))) (.fork (.fork (leaf 135805726941411) (leaf 118207768879239)) (.fork (leaf 633) (leaf 437468783299)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4571567))) (.fork (.fork (leaf 4276569) (leaf 141303419248833)) (.fork (leaf 99517815234611) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (.fork (leaf 132507057823917) (leaf 87421711769627)) (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)))) (.fork (.fork (.fork (leaf 54499815) (leaf 123709085573321)) (.fork (leaf 931005867666333557036501762104) (leaf 4555255))) (.fork (.fork (leaf 127005338427527) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 135804116066455))))) (.fork (.fork (.fork (.fork (leaf 458677773053) (leaf 106115288703129)) (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 53975463) (leaf 4473333)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 4506065) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 4555257) (leaf 58384767))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,120139825651606370488344,105665760641232717844510,8151543455005983469279744050,4376341768697282874661108975269075587159,64095750325580225478420028559456,3961659608259595000986059673698,14383355602767971,127596536630518583402,116292382422731106390123,8451416384296620163979120750,8448998237509485726276882545,8451416384296690532723298419,559878120757257931113495510918467731,4376345500660649946568466981563312214169,147384471716,127596536630519107755,8212023098997335974059544749,8151540208379026496398659758,3822993396831870252159535780015,4476666848432160529054060122289,4476666847251496850742610890930,4476647504438383016675815592115,36775956660,38386766005,38923702454,40534511799,45366939832,49125494969,51273240762,52884050107,53420986556,53957923005,54494859454,55568732351,56105668800,56642605249,57179541698,57716478147,58253414596,59327287493,59864223942,62548906183,64159715528,64696651977,66307461322,66844397771,68992143564,170744811725,7933077041195102842633949390,1901354979536,1907260625105,127989809984170758355,15624128417435870,15575371702440159,1038482444534174224814306,8451416384314775299976958206,303476245283290184458277123,7824191961460051536177631493,2414432684983263628590879497600139828944789905183001,1761687081242,120540664092,122688147742,146312696095,150605435168,148996395297,1807715524319600500703966713974811319767335,145238757672,93546141322454630607524528180994954336668687929644,133428187438,149531693359,7824196683826534405822845233,54766539059,129132171573,4375833734901530607620329944518863458616,118260847290719539514,103009051139467647226171,1200341533860421441271563722594016331220651531157606722,121467608145554379080,117432083801528930646,121503834853592469848,1344012992422486294958008871585589908982561201649193316,244597424051107799771622916636940865894,252573684006177816238196290913606439271,300707184746433506198922790395136668961347834231,8153984033592630577723019642,4482700129461215894136961126892461298044,8560440773122258826367439233,106551312390378294972802,148461097347,146850484612,1840079802757,8315993375545137908655853961,959924146214113622600290699,543083334751399698791601132441538960,544868186796521045788908490554708369,3644632100508856551023087980946,328339924373105307060460657119346495891,15324652449206679,1797660381594,1803565961627,129130860956,15320253865824669,1031704150026294503215524,145237709224,1798198038954,311057201673539447808240220712296157617,150605697458,148997968307,126769088193474859445,1846523040183,1852427899321,121503641340619854266,1834710438331,15126698479161790,15478992077164993,1028742545615871454319044,1025495918658898573234629,1022249291701925692150214,15223485031092681,25151980588367353846827924534792650,14682447462109645,145239019982,337644682622688423273093138116352283087,121467801659600867792,15474204284391889,15421421283807698,148459786712,123125328636371276249,15131114779873754,69235813989854400959545846600156,126764729727234609629,38682501290526603175637321275183071092642275,4721985020816235739213540194724495856103,32129357318943664109058115315831272,3268289863133344097525284803049,70581075010332554258768285503981,1051739546661867618931185,567179788214572678761046820105851385,147386044922,4615343940339763719919879950843,309730488805481682230601140518833459708,225985959985051634747715398348646781438,128386170882996212223]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 325228967872822641308994390688670222026368470971828956658476450721244603204161048850639347756688108228922955869373360979616623786338422000990219299853852128951882287805189191298397479627400049398084243298902932399882433932666475430978041567043676869542008120524997578700087666875629173656502408078467248839589947199638914828256113686145248336054758423583130539819704203237518736509498398430855286819978602185039771594833719384917827552178307414590076862933301073638361798031395448403841110520571738440628872743562297789902763071555709439539828598355128247573258222303603524672669553084198266382426674185652436467967353363340407569100563646702097422551928215508054926407156086718311158560283783890272574194708869635177492992954575736780080557581636266860136423033272368556646416141320346296568425493671318978102757030260253243380170298127355603826478312608046362370211880223527488425603866505795799081755635630481932383724893589531587861060997577654156869796377004162634218223007746495925685012102356986128976605948176038968444487292749378323940234984294729298523522703477225913041707977804690134190393782566535381442223574356256429555591339835679505814837022065690864911770604909179798755611698450786478127119482445535616858073310710325402422299401527226241865717741607771065426386044685737303687418170310030414146002518027879769328679606071414583707548217932225965662288927657103591891724716890494690938700882871776951520130906065048452721159043895808653218601346670000639726748632400309624970562287847406803232491346935274606158845632618818265020077586841405956870912528272395180921774241504830690785211564674257865381564660077314251043290802519589914661657274534741531013012774681061320135636499286754148991973470658722742453467772828249545498042887493949338883745461165277420288516930464164383716362056087876233702033534099691094370189460256801253458514693505253554649695004058759051259789674366611635715831431280221673330423363104279488933215449764633573311299163692278297722975485831353977946564433414873538977621967067392421906980527946414842014068387999679017061283925643084315098317256812167042578873172430559022289482689105684295618268975227247061078840539943937870365717496756731404096711578871688636371052386749243665575152515896249987556402201660617661353482206611405487256743392903023364892370229442275151193834771877949357892716267976728479815832295845812799410458665322877387758842504590591043697818386793157366202189745272854565653177346914683853623749449481724077013027913821111532351061732442073465060336842039258330306588886183097050028384714963563785269756529115139846824447408865627769525937253682046534284282434773517679866731600256540331470134360252608523506235198773408340727579758183132480336566160830229383881035196924403971789489008433459078612380555300767269081547528495237120256986453954203786115607053833593357474853162871599911123719458767161978017963957979664867457167591679643467815748794530394697700952219530118080495662261008139021640348315757832459104019693510157241519196157582353307066521496166681872794796316361960810410671210971101685929492198907286465364355919761355341707548421787074605922220236995073525327512954463183615390217512013853404264008487003035067853339235411453641601664281490992627327673946974932438149360322018312540233861563935304351733156660409153557897611436767595761474645471996544170)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [15025548778312193,2595929708784708785157147073648027818684162257457713,14928779943711284,122296565148254540341,127161046494980149825,1051739115552189626389058,8398524109233535368553402947,8345329897430965788102201924,126372767029025149509,8371927150906203168004215366,4479558951170266225448576537063611011656,27585295333006009325259093646643785,38682441475266792854423040603865357403099731,128386126751916298854,8451413137669663191098036841,45110495644783211040979675639321194,38944454999495923014058473184825966,1041729071504341245629041,121503834854666343027,319034273459795795980923271567020921462,126764681347112178295,123918058929422537337,4971874301383395579727426818682,124314230557874655867,8451413137669733559842214524,121936281575574475389,150607008382,127161042247548441215,3367337155829698736964179202688,68800059097207241285037682954882,69235813985132034476676201386639,8533844405090736984523903635,1870148244116,15122317612913301,69907439983678096490954147074713,3268289863133308068728265839258,70581075010332608579074835452574,225985960004830868458990729612585734816,244587119903656015021492240195308130978,15623750214062757,271179793743935201531046476141237637805,145237971631,14981562944295600,35536663516926800410117125085893297,69235813991036703948119510979254,4736615763168766612058005986942802563769,120540926651,133427139260,721432659414742996290029622703245380099675493947675328,297762730898501753850008625134205670082,135576195781,69235815202176403069772645077703,549169008486529847832570688017601237,147387618006,297765327136073585753056527721607205593,1640342680438055076663058560496212151691036821623902943,14590089022247648,43893531317140859200334999466349282,303082401606292808860307489078749958884,297767761025218769955777777254577214183,15623756119839464,121900248380509000425,4736713942984869075854294350433337348842,4446932103659464068746516370156,82949852973047826185738552011429001487106198213358,334986226591506927531424716490396046065,46710264562,148457951993,14827588903342852,1045270882404120682926855,127596536656289436425,249914985150582943811691784691282252555,4377674729290289191532623603213304697619,36696158793412051756081438883673414190600981,2439314162932649477057553701424044519199511,38050785728366271037101402263578884196897570,300704310045651759818437364101932021663586685733,1038482426519775446143784,297762730957926503398663511738679300905,69927249525980883532012458185515,24015571421208787734643801228251951,1798197318448,122296560900822831921,1051739561584473791107897,576495316749756603471949587488772940,14179337922351950,1845984662374,1038482372476579113145191,196739374185455023465907422772568724328,1845986104169,1857798706038,15482503024414868142989835921699463350033308940119763568093795797306504674930363306886,140938351495,42269611266746657269405941041075081,117432079554097222538,1031663868564554741027723,271180036934751020713509114522490377101,244597423456874819511891398246761239438,1031694024579704590013329,188762951406608727174109169737261257618,133425566611,166441805554077199733051202873654011367915099533290158265251,36707436011432756142875011244777478044095396,36843219267795362675362925625846748806222772,244597423595527730689330853911855600565,4391787066999378865508989894490392204218,64987088914085874998857036829627,8451637450077511537241461695,14836409692427200,200236474558579816371931846038268112725506325451718,69927251863552292394157164565448,4575714142308980677426222142409,28052094519704157749233610829226542745906085679130282777000076758233486303,8615850366308346440286311392,229802758305416466107803913635790120692137077094247898879905678526862168527860,295243313433692390746240642462758092836543395042303]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 474323803449476734308700580448665856364302499000055636030414081691819426371847409886740837753419323700483896526230885094094388344268831037087301770016333382313753536125737235578807249215113221706473479251158268493343239171182904037555781535786125681921906705829230268361992044774445012713855220288063588144051558008062938633656330295993140679744398753547725819825963829246457571070183938018545964337970279933190830275108123453487442806730484177613636555202338363141869222197678584588764303626859488815329824176947951179631598938317276945318534938522006299951438285775720747101770005194154632062291711537771300610479344752203348638923957177667447596709677437340361042214837805197467370609073539938270595776164334879790645918222646295474388186909446959563221586138194517382897233733469459182603165688616383338722944326918048744531441134557838063771845359112258594427498361331252878545851795659985606544433428806680098220767947453621050989537008302320148811616120286625459959965247215225089256844130283670215377087295939295547312249831820273404373326777171048023036532323877086746939593609863998367339078862343044261631826793380167919185114828706555421344852665286826492601712764267006534994592692999326634900416574125752953205919958990910128303722124952731795240649657928306738056530800591316787808308071232535596255675266589563619528665986491319963594055662310663633237358999140764742538139734712049727600809134034189734681537130624719520114301437049737882296547786724084181447149641250798157305558627694385775581031679778000097867002899978617755350276578101125708162407140281019323725565004708552767445533522409185224166641076181684312556476877937843363470064233126948509270359261325063038106639483778671799719877751672577549556249967679587091139344704305612524789532217393544400355242042711304690817434510266238783797020313274750266609404491826435499855107280876643619021871514281265967556737780761181210349128783726573926340677148278041272398333981170034430268712870123409859081910717447813536657645183401569496420329165191033049156942379164649747526629441425263224254059117707832859070632981786750878676136252361574966027513441678465945157447187466602633282139929610979913332644360247538660574626144559649400121806318433812218743994365377157421740439065261123029945963246261969756265741949742448824744490112224080175522303321375413073059435706682937372186463449046339227005538035458190469421103416261762218233035324220615783237731770094185875119993988636262142325942485566036655990905336959676217304177530389004102966985232358475195051620374136899538890894185243053200448059519335128770200145040390086414073027630662823744661317789576645147584382217748471385615321345340486859542879993758751387267847911445896090389603696274063540456662934065402718461620483185981789947816783889123454510879916758785083990873048769964941730649900195538563078460344113204580824631925948788522377694021625115562496539342654849239770374005695395202008840337771318344306502688427539219021464396323634230918034440866787937531109303446715417390162459720667116019642493340324158159534553498962958897295509078787449764525428219266735774426062147895161595476715604959710953939881468203949730820778060633864808547786296165505820846321437803450407302078112502543349814199519583273738147892244156414241622219777737061829365)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [312791306084509853875704544168225329926686430885470777643345857748019471077124421074461388419755499278230292449563757,7879807271528807347859330162,4991683760158820886944415487091,11614021588820794455388740058543380800492321269014600631786605220993,8507248037779784481425691782,36707069096801454345566233332024195258881159,36957490332997275141724112059820146973316241,128386078372599272598,36957490333646312249040965513386459014468769,8156659550091542019687158972,4510083166089605104242175311648628249791,4539326181996873253446059066974795830465,4553947689950507328048000944637879620802,4583190705857775477251884699964047201476,36707085047537403764556708177708918623016135,15276268031677640,4479510922186552039165387749262180324563,8345251977951424170941322459,8318655609919902329097786588,8292059241888380487254250717,8265462873856858645410714846,8238866505825336803567178975,14735224557114594,4575714142308998702820921644263,5358039045545741793034449818857,373572926939855612847598104789332007493302650327950485831642092782,124314375698778887409,2592645888589828642099376601812189503019603395202138985708063625736519344833680903161949494153845187864558851752177276147,147385455861,559878120757249813249022404493907197,36957532869591214473665751888778700026647820,2177967339659789561440058879420840522781968,4338039321449963725856814863633,4337971620718603565688125330706,274454940333379726998607129,421294367103650763676086441013646765377083013492206781189237249317,148459984166,123918058931033347368,4912455596463784758257938601257,297767842154853557047076794422966359339,303467979844908465599124784,69235813991036703948121926898993,8451637449356935600889206066,38682441475266792854423040459743572257477939,36347989608005851935649620457166132,2931588308253025844315112641846,29857420400348812579478538015905079,30506536735829361033118351235913016,40891873363221060489675868710016314,37970849813664483375029323816408379,36997363477330665144080504037938492,24015403004543931401038843736167741,297767842154864438117323086832750040383,297767842154857184562459473043582358848,38620193939783666787487944146785602,3961659608259324778411347678532,4912437462133768681051288769861,4516285764802221305012859180358,321692972949234104031969997296585807175,3307908778618033211142551573832,3307908780684068547398021354825,4595523601084369933857034868042,2693854246634682870958395888973,236621000826574076888484617188686304590,3644650234838908665829292250447,3248480404358026903089244673360,5070913132336882697309109884241,3644650234838872628229737813330,3644650234838908665822849799507,3307908780684086572791647114580,332327446071478709594743429250420479317,3723869935610413541557664486742,4991683760158784831759117456727,4991683760158820886948710454616,3070166259093691435659924542809,288462110706147077643479683010251003226,3723878398533908756920509666652,4516285765982939033117445461341,4516285765982939033117443495262,4516266421989107470946063881567,4516285765982939033116906624352,4516285765982812925730270483809,4654922961124831598195174479202,4635142517454610866992379991395,4635142516864261006841076127076,4991675297235325671585865274725,273838817444890227954842297307277170022,4635142517454556817199781778791,3723878398533872701730916668776,3406927058127680724413459469673,3406956073380423191234962265450,3327718239459457803827758503275,4833217762395335503453114078572,327010534009101211001715308070612407661,3961620920271913868842934474094,3961659608259595000986596545903,3961659608259595000986596676976,3961659605898141536976525071729,4575694797429831507103957063026,4575714140242945341170752361843,4912455596463820795857493038452,4912455596463820787054957565301,4912455596463820795857494087030,4912455596463820795851050587511,3367337155829644687171580990840,27585315112239720600590357585597817,27585275498158020602459598824805754,146526066145070976717710275041220724235848904054139,6426488673036848822591930854556709394009576620781679264759402870658477777327484,200237143608161020100471015685572772423209382811005,10125714474249002219938788087332641783094023550,24442929023264137740714336674593275479185659263,1762224018816,1774036620673,1810011362690,1810548299139,1834173502852,1881960846725,1894310385030,5486784809631421341623958738311,44785719597174923942692205560665480,44461201043516497215909049540089225,44947978874004137306083783570953610,44461379309302662587322272380753291,44785977091124784314196519618745740,43812421430149504133847051557016973,44786076203709068153779755927016846,372204610532911740553959383720701826447,38803181887362579871762539768573828396357008,4736716539004507844794726368940751525265,578212002633638396551788109022762386,4736722380576216223084564762222084167059,356251520467025963930068595068208616852,42837697076396882880950791602771349,38803245693227757678421519636638503999542678,4736724327786593931330864671223300691351,146312172952,146312959385,5397653126802873961831221794203,44217812128272677170821682524657053,44217990394058842542234905365321119,44218069622222537542325996582737313,44218049870799285927118155486926243,44218168734806821381909232891008421,4331965884616514659564781777939880580520,7883151592712914041070687659,139865724332,139865789869,139865986478,139866052015,2836760639152245844196677129530331121489329,42269690494910352269497032258491827,42269789607494636109080268566762933,138791327158,138792244663,145236923832,145238234553,145238627770,145238889915,145239283132,145240069565,43893095480028267547037878207059391,43893650181148394655126076870432193,150606419394,150606681539,5556109451831402637018309694917,45515886342906384077954306606962119,45516064608692549449367529447626185,43081085991640702926038158618203595,144159577548,147384407501,147387094478,147387553231,5437267208060006130627993769425,44542588175880964269109152603313619,148458935764,148459656661,148459722198,148459853271,148460049880,148461032921,5476881289317138299424765744603,44867027501375695995801217406473693,44867086978116139380684467528078815,148998165984,148998231521,148998493666,45029366006368604359283886634178019,45029346254945352744076045538366949,140939728358,140939924967,140940973544,142012093929,142013208042,547221897164575450549104420306556395,125503519517135869421,125539552712201344495,126332283006326478320,69235813992955435547764557420019,304718471399322379978114015802753807876628780533,304718493177393862957789758715860852306566288887,123125328637445150201,20455298229640357774873797298096973756884700183438398973,4512126498351342159246572973008586282495]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 642847062286033568802239638400632746467928204678053688707500634850306439363451918061263896261633284020785666233077648850903382223504819656158706336267268897710217124635784284754584934410730290263274577528638813286565478875221163900842582033979076937434806544882948890770739312914537934800955930468011067126620751388101143822272752154102025768463415234419660950959485167849451902905589316107566576111509531066842359221338252607886889957892339642522274889687542052240743441869809628836565376358090641765120266424210373678218789673413352083309316742015679554380620338623522513346760052612251519131011148037552530222440365065813600432092354798463073729012216535535161428959947107690518090256695175590743488233545345285168812276144849944967632865619279154830929854653595545446319010690071029052049838100781643394704399201529849416397825327257247327650176836618174871702105682228540416052424375480252979790268373646235077054427809036975144966667370086261194904118880480671545273174142401182905208210717276787591562676013667892315491492755873759413958360123165360253421154718976892437174629169403144705500814336619669327759192753739181914063562523241926645523141023862287969933726715274923227122692433897514582229306161036758781766703842656822128754306656585572841730737120040580454616671019732964142164765179470450283769690171119956120177384823540569973420512695677439351548853002254644034541373451129270468512480995743039537138830278752449788320452023797809391330752551348024856000959422253718707193247234626185732560587902251713291920149864863327728903598732052358300687028809563545858535806058843293741179215538677672884891316422292033455829669973134449431597500176189773135938510081036752617924248230828969191613163807475515980950167434596831278229823911510585617542403720831665888956813885363455313189826582242521968391403635662760930274595623389606935943017122616196294350236220917876961060566151141213386088799251742972803104249501840134687037002891193528783071474744681515400492493053852491944917031730752932535086088841462150365297474670269719640486850916127050107996711179767608697984762665311699460279334819024395226560714141220312882330005750643896401956699426937626145050698457335706958643739898956293681492822542251697835988751335525087496139787454851626210497097344231400670100924085516146429878351276412182078138734035130348128519856877971375174809925026953225122105479020061309809755291028896614455814575945430670269789857151086327970372512250793259154508320808893037099069734830724576126499440525803560947282703196101858649074399189788090713315695796729826573572236042246743333832313702696086604061963860692033317306014252722181751915812365996564473816215534745737207464644809105735502970966661668121927456849587425833551186393921605250292254570006150640037693457440919909672466860232197909931389190722981859557375761524951471794923342449572013013642250841802274910232996776082816428587642898372068603952428907868333933233933173798694731098519885123693914228242205271593954191306142548675458937130452299203267126057872965255699110879435980975039130726451154450342142614166345772529360484024154782125373034304129237369913767719366055515414244705189224959369353776203527677326644067090200709792461319069831931069437106369939992630470437367201355033106831585288679848728178265357472201165697096585557074372445015364775771685312213166709337852420742231720984525324771138884250008640616364424020425246318208036452258003104784897066081425410925445594546974912339235464258428465433025932007909981655953706181070343869136930439364157751996389820490721836611971035686033366885316717940754018060789371641715850053240871668799840739673610)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36962998660951939142250800645802330245305856,124314472455802131969,558093268712135992523297119877666307,127989809983096886788,8615846824533484254498002437,123125280256248845831,20317609429279782822321067702287476302017735682907280906,36843219267795729181776880734129774940722702,36843219267795768795858137866298572786439698,306680969643900299284082773380407430334061319700,554523564621892117937061686239761942,554523564621893003380777224298436120,124710789224084608541,125539504332078913055,4586521565243464228630873813984763254306,125539552713275217444,4601143073207005451210001295472451393063,4586521565253371375722615702271308928554,127125013299914675759,127989761602974455344,118296880485785015860,121467801658526996022,119053577583770801720,119089610778836276794,120710959421247788603,543652193074331871110774166021543485,2463369306589456000296122675194262613427158792640063,36472992052585609469737219363277668569781827,3049092192575986951805936803254530428999237,2967424424514961720574726897470906058249800,2989202495997901782236382872346539223782987,3010980567480841843898038847222172389316174,3021869603222311874728866834659988972082769,4476666850645769824497083455059,4476666850645913948481252333141,4476665639506340921022762554967,368212706992155906232803714149001893465,362231181011123784804736582377740342876,372865004977403111787967038859983099487,27422946905149826026989548906583650,304413576891686010984105447355374999141,38620203875944978200125131056846439,38620203875945421084130091742369385,40080557174451331428278888808519274,36186334530543126292360011998664300,297767842154864438117377160818630596205,297767842154864438560189097180766672494,26773998937976215624573411356120687,26773998937976510772478590708946544,38782482959815115313539482408294002,36835133924361464179372770690438772,40729594281769365617581106337093238,40729594281769217737377141439010423,271180036934749811787599425701745006204,3005520094411442905564027346306787143685758,366887292624202845604939561667837630080,3005544026357473576047363135114132470994564,3049100169323353699370675084865398802060934,350930876480842275751744776046918571656,2967408469316297797656129390274429104002699,362234994638955640049776236956856424078,2967429742643968674291387691840130201851537,2967432401262328468139465179081774431311508,2836744687442572381413774947629590805649047,2989207814126987973786964487987984642774685,29856826167367814509814035403675295,88065510182463744664310256677642204225757373273760,6277775275733387951605949695092331403087179853724161775266,51427535046832368612803519966610141151365862663715139806041763,2447661063330048512720323292452462393105861654451882,528804409451703547040136027015583414,69909253375505328485190044751546,8533844406189608695457748668,69691375927705657841269740213950,2381541227160701566647584386968103480880569019111104,271180036964486970131713954655714940609,37212347222892514637212996701470864545584835,1051738321682768973371083,38133128897534620452421466362975948,81963795899049060263582316836150626851599763541182996311447247,10005346179083137239206825704513470441249777844325100295889,1200322533848503397653905543565075848527577961305216725,8478009210553279853588747993,567164715056655078543100153860986588,7879802549162324478214117085,121467608145554380510,8151546701669182551683340000,4601143073207005451210001302069521159908,4601143073197098295116248308012542858981,8615847119681389467405227752,291121621600943313329662244648699139828,32453915548341664379848678221158133,15239654600551008621524439197153855891148523195312629394828874451799527073251143554843,68344497162750221343874805241630,29856974733472189069246165476153120,37197091655903555151943967612410664847513377,37676166691284854024909020172419562482013988,565232676908339335781865885956937536,36711272118320581805234073728503995969935174,7965365632176601307259180872,30600755633355940208287539752824830126945647043871465400009338703879653777072024459094,294727530659368134573613321104687364525334304600,294727666776302586936353454073241758413459920729,1051739150345117590460251,8315993670693051880072976223,8534839054684247048303482723,536331471165347983835383557687187301,20586999988186794760445453190219685738371541200657291110,1017796322570415821774348220733730021187127873902843751,20586999988186794760444885253040222548750544080042301291,68297809619693227407303596332217601510976638589758493641774964,70580908382810644895949970020215,2529137504543194253900765099581183598892506882873214,559878120758468183801602772959041412,1393962083591657975272665940582864705296262,366887455121130308600791643515655133064,36472992052585668895694808339989382037313417,559878120776602071095822210579634058,3644632099475280368362979760011,20859391376624502554632555355297293731705169849326409618,44866611522087620568610942036580244,2439314167962716772951626198374783740024725,8425041082045989695397926806,44217574414771062262949809348253592,8424816769656296485252339609,8478009210553350222332925852,658560318515705160008296009703722559315198462221195166,2945651004599384541626406700688271872792479,4599141441807194467726730384687411337120,1404067682865635232410713504597366716720362813429361222193616803,21238985382534567238965306516542236069512468095351189325559620546187816190676479006506598877977171773719963034666085541582756,22068053987224314990913578076608422,8369199393371902084001929127,2529138307680374873697477509778759247929756597983144,4601143073197098299838614790882188072873,529029348126754341461529853155186602,528967173823801500350312576574396332,124710547331526498222,244587119903628209580067151134613477296,36997413008231601166673140751898548,1041729107541934894618549,1048517509358860717889462,69909257002875335211928843458488,35992595757355259388912373816960181220775865,20721134342705530656902816340700610280988269038752864192,35988392737945799721885320467704800186832834,576495772315336434556851234006439875,8507248038050211569595914182,8507248038050141200851736520,29856826167367962137818616701556681,1051739150345126180394955,96069906937343759974831766381467940343147117207918697803508998408869850,29856974723800044138110248872810459,37484279947431151083997409745246172,567244099596145945448374876422084575,124710692467061364704,567245862637950685594807562069448687,334986226591490000208190409502608758768,19721992341941900602135886924655322919983420502490322929,1309861528508219086112880831505665932816460311950301147628148722,1845983221749,8369173125208409307160057847,6262751421957559348741274549348211657583912760581566063237369544364797240383487]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4512671508594441220665330821992063922714529131468713666171240944220706162620130851633691435846390627092104066194068481341403989833261302022723579794690958322453044056779873986645715592393518113499272860352792703614372250686323653398999694189555245393928351385373267171809812311209799491384346948903605928865845030138642266093470704292277154543306019544362177901177425025240102764539111358256975575091749901356831209339695691739675660215026136895294994632125590433953938738260339174330227019555485631331332777619214363296061432235109004883453009712432923532100074344245081844910734179017913846690370268854804367939605114293540434835501779405630663332350110575748711316009474461795714514858088350604591437428982730388850310835393272192806743384242218698477719614651725569509273526169528732833582799832237821367337170537470980083873080184332506956368846958604124153179042673626445327687383619102151607034118314620774322556822682477569055410833958177227449055687599419083018539592185637283925718708167968700856904273763165940515100046896161779197693380783873834045280515681757701055484821154956937274835554172528366363069848632175239027288431352266010203716353478415267134485720796305050003931281236653070297015978185479985286552103086486832728056427804559721480976270270719695999373005454446104453947169427212821675153102979617862348992409736925345293443672803180535725263445778073370415627080106510740523932827340007638279266010389532675925379495452138777392395689666706740778503347397495222589693521627960388666417005257818473001885648711454527764654700938038784553731616019971537598954433796666694690585845412613120133637292437768028037646039330245760966269885171086257312684743619214781454890952057263249976573563005730771499960780624271437189440781019986438152359725632236937522677545134780988602125374078714096964591218035757792194678072978670307011055245574886253490777629459378699916433198774573725485539724981349983847077735300061132281134987846500008840832406090588798877351139740017324949352071122401742239141046934855364817034126036505535669262154710167815670290820759850848549144747883076973317010890603322922395387337351476721786693417857766552273104468976064298398578427714002906077125334407279141095598923804226992589184435266064913017848550046831636239197933363516267547059358525285334035509590486051367882329383809379687702571417761914156338758382703504979211692892611931866580492888121778137244740354208984221473038911637593176831203712804717987169780938944935280743764749073027249498421487842202585608620598097141191779948692671843912549979594151626561222652464807954556021187578434563382790198563585749600456966139903668756606979333264939703847637769330422045123857742778284882767298581096332552971643929956396629204882842010884708687220989961423454105479199684126044364757092377323123008528897718265323724315264149514151251842893849654913002869076612416596968607052640898640661656075403555303184410235710904079573882498530500186194674417008698084444449896549961818368394370496236766787248995979755442248541211415050440394917640109917464188243345745624347939623870028560549526899886500222559719429233712949108843346220547097678280626886528073108227364995227492927586880135585546888893016326201500691999202601458187899373818985450565769191742086606394945260643704312846128507641271302068289470604919349278886610811115408476902459482865240815524971662166176946192821)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11391492407305896442882764830329341367921089474029659288993743869963,38067225435891838160488710591369944214870029,93308788482253900918737937611800896618198554293059307250856719363971094,38803181886794910097021160862064380637222936,27720473603563357874777506634748533460673433610747316387097311063746648102,307071221517524085315119916800511416361,2529138307647707766473007996164389587363111691720746,4677450348870318467740678905837886707756,308768000409546273543840592496211931698878584880,69909260629505039838295317289011,2529435353573752194373253251931781263538371350861877,2592645887387374839719173989132775437463462837185789520667003851934386367409189882303269971100431300691557275799826569271,2592645885283043942538863266250750866956244995478859729416241216410762434958751232017672653648182296284883756626762373177,1508699382626204477849620033423121819631508835466483859,297767842154857184562441458645072877729,51304740085845208646929783377734732904441591527713388653379266907126482786028984491,570911811031784087508575155484432556,69832011851405051812447178713000983923766647245030834808026254861950223090851333100943638474767400506412407733441955731686,10750195229504924530900638385899874640948467947,169771786694045369750105389278434753534068467829212704053580,4686347399584424572515464324639320042794348707010071776261114082220978831993377320080728747049222217831690501479887956382765390227,317876188716927786628867845950215517285981264276,38803245692984348953718776250015560152553879,38803245693227777485462443386645882029971865,20721706229928632769135362868149275509494318279295408545,1040578156882175212405612456713086623003942862638066424978966689374514889162989486326211464014371618845628563560874,266530984253918915104137694902042499499,28204927458315306794904973970456947759130884380333676082420363261102845165468493839232328112572,572063891550833078084969570208290693535342116221969877441327978924207436964815642246426470359420051471415831044862288972585469,4722653366836945422578571457546304428543]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1679116165875933508601626889551892996044972618701934505542272522634729295078373134857904396323491197575715082897947254242904530017260719016817612643615981907201331538085685662335168271934265169706361185957594319011859625607354869931175408948238496837997882810613549043420590056114263299270755260329735176731325944367873255702930697360625713222095123365341813081614753704497466888047311428569060079673161367179109773210076953344400349948991705239850250245033083653252874355724740067369706563362173824855133934589538071861795392977419457183992798689418584766728114297004442708704279683038315358930906700864453315990679537061086206406609985970395754244207423797137332150150068400681136436113459475308854636834361137480907537601411653866283001210923539899119607566980601860126558676606698775166626993593273740468859801266572694513100908657775065592303428594335884605578279350653815895808749466423560380058123009694663247014737450099160481315827096410873706366215001773073569931197617031632604670871064486768924426584019797265178289935229743919892208986851464171329940252499709682007397544608060551871007897619242590965633527179940230576026375355972550354417390942165365718687978029335456686737138915682665256281662853480396578645451063038157791150550013357080309872854900197353909948440271050068104482275798391750405891356743853629516086750317129772706905605190297067163970518349865298812780375504957698802075462459366653188937699841395404720871502388652918773219111246155170939319264161210056735496043949031915732921525632110427751782332865536101566426096253877857490264126655925878720491471800315754635373728340470921241402671052104722380479938968975254075703336501594650130142784713677198797396713010830769467488665541797717231244344237176549823832364674439387843823819410265319156926048960160152670418686681353284471857700680281124531541593364513861568290390022432189604369150674570221408086087615053013955540730834559955381950156150300678631435773123465675938906791725068173073405566700026909893629064885155384410085328704808416057971726539959531213162073470025224359287477557470621880951211743311443858904736845162445750658827858477406906869749675411883603870392452384187235618137810686296941107305942694780877888018868262058060880225523245020760546279891035494504193101984851769291612643334215821603684157328095417267968840729687832344366845985651525829234967884796067140291211739419239565566801992311239564350357957162795922481039480905134790640669274106460452507482575336488312877649790720104738736609743541430201465861686688903024810323244262088633215229321077560825963073656269435579915614586728153023945049116644966973487828441774889195596525933027293273260392013532429017948250500198808772802177313074224529856433249569209227126278984922494212994884269633535612439777792305923967674557651583126924346907534366105037303247363905539560875096377140835016357)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4736716538915394298952778425544968346227,570911811031784087796875900380322643,1040578065088466581887709777250900625034829656838200795225556777582423281257031186094421496994986323259142508223356,129130601341,38803245692984348953718776664379711219473278,570911811031785120832558426624695167,2967432401262328474184094277154920304843648,2967432401262328474184832146917868686908289,2592645887387374792682073679583911254813815805398524038277922513062474946873040709286379234748585719134486276554360986499,2592645888589828595062276292263325320369956363414873503318982286864607924297531730145058757801999606307487852506711694212,570911811031785120832488057880517511,2439272291520546181833897151003737662167944,308732605535057892143590445091830512947705256841,51297154795950756212841517208334832667969481005371226994468034592465677551340198798,570977825789833797331625842996747153,8533845291507447745933613971,70581019604872646338391249361813,4763902791749539125270043696022,3971621166606895749334604192663,308732627313129375123266188004937557377642765212,319035490661869588324327663928788130718,37731153500126742992068947259438750018155201855947399440593648141181780666333255277856814961499477190852737080223,4736718648513749867438674265843366763425,37731153500126742624913573932971238950963483419099582703838028122722642588464460628828420412107652966968436300709,4446990141692481774895867894694,70581019604872646303198287338408,308732638202165116613104059461491079592611519403,358907218764032633552238636511575153580,2603980011265027247874289103612081790124677924920240,3307929330356966651036255099831,309095714189216347810672785092847264803169228742372971086345717266590134549499284205515633668596194522674871046085573,69691365040143220607568603323352,323763708735397409850567770477718446886304860261537752126844289453762088825949310025365965822518907977293535093983683614213847386463247334,53113661641355198227522363466576442315204888386292059701950317022158753612315818956607165329521225007150249057091051622163477189260910804202336656114868485243482731752561650,435168255954933456314394002723776522797332690725881346272129324445624085582660861425891780802436802994050808506649911431149857799183747257272481346649929737133439933717116197887]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 609423284288110288183760053371592624545065863377377511157676000152538310166075495228916267231876450636611059154342597361723171349271540657507721936171525114457855569040728090116016152489992694376524112285804678615581686452289023843673499635816844204948319053769557858742349779187712250965415810244978596978036233647125912981274985065655294126892025001951898768646776866723135813839878592426655753628614528602490875119707461608571156141912053902450202179921716855869812986396719391885556189939749912291874908250653522493703597450028136652524644421263608195569034868163428528659887871296432426176727790726329881268383221955014522910672493929616975096871433100506591980925488736791539469459031093059387835233182416324589449957707104892834499327505379418420315309948217187002543111956428639714952181660301106210427860593454052979538451628050400040617567720853763365167859092118826109864946956573490004983379817898607158863677579418614494454280837555554857548633627169241319858666339626327097777142694010700132983262351809332470654170038451336721430294270955697486324391927113317032294255972152474643801527447675912475440695361942187428809988055208155512932078396046908899423222422953043872053186520277844148946845219568273760849648795588050717198244141581573246207991337406076403546062745315256918940270657545612169277987777995736814739714418345315927764989608187013664551973895196067565271409041117769004925245424041403089806409165738918740236881927874252512492422932731458442289312505724393298158823026045256740233658652480330063769476472939400826521409760322999885502409083199938762971399067240359736541101571670780542246283850993648907116823975913904154181505310636888323277500897696181055318351777934084137706023133365027016248063605247322673842300524792187434801998490093926424673114634340030565507817575217140608750035828459584817367335683731136915810950142355754214094521875968004874691146188849013080760942587145039969313437676983870397863537075819487212510603104077020113297857673333819493119129602433293150185729977772433322282036488070332626149078742559707923351546140234114080401264006167054280306100332637932042774839860754056308508572356680913693690171247470564255032233404576680386298058634492017423433255373225516777534071469890263271696918017654923250635553954549073027569989672241763669183370782846056439992915717190729983907796449304846242092709573169300223945896297488602612553322302270868677345281112989053548172508186886226639169370889168661472543956412374605331877599891310166727258640997111870080408277001510543632040609519689321686467582974081003580113225122889507646881058903499417186111900287777062526288157042933019302829244326831894545301326666239538073654895219443681782733474410674350469045021593886968638867527717849542351969419949684967916554849997952541323351960671130247918067722596440890234152457319460965776078581208459731685856896711284220156779067970609005447242234221723015142)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [297762730888598233683335595109912681680,317620749647430401280254053907594785046408110313495454198063176950,11419114134967865321017102849302295969125113092,2967432401262328468139464476502626952715705,4605853698745940261830270255489641431238528293693471535952243704364081451393832073454382650084469377014537658,220668398984575424452448896747565358524,308732627313129375123266188004937557377642765764,64551319513147369593760334847429,7880733741073656191928868294,536106195751264281188677644730867146,291119349327285688964126331932235636175,271180767418438420582623331999615294929,8151539913789796376506342867,36707063115356602951859854686460380541197780,36707063115356602951859854686460380541197781,2967429076082324603288062675563905038327254,302790669853554606822481183407379180788742462938,70525617059532784101078759544995407638872422358496,35536663516926800410136914683993569,12114131904622434874249428088745404909941162363805573258722,317867902244478330172398832519661052210325757412,2221506862812869276928591581545175930641893,303082807254484881892923334490434149862,11182308758318382635477957915395671665306306704912591625703,70580908382810644902549455969774,8609122225337674333951574607970674652257197555,578199039156478248738738522048011764,578199039156478248756772711766793725,359574915797112685091926811352596946430,70580908382810644904748479225343]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 38662986939005953236468597046253995725988260020927172444456763458458557480982382499943181021804379668990496216622974981593740553202623030443483774032785877409248108910428387424186779454299290672087810623170767561821647716082476599737512323173559926737891428412489001319334663866586279889031290798491098761607139286153818312776474611525399454491331306610680260538372648308776774937616769092372024729682265732651830001545095694344998522763166198072115508680543361241914657005544225037974343698853942926120544488402671734142916771859058971968428815121428067479334203590755010939887375072939922648482524880614031560139806880282924180971878939912634050149653475358313503746155381021352415589785927759170774730560910097978227837214818030898788329221559743854083883216752269770324782176836204000615234869126438980951341740262905020480592886543488367653483384884643888882096880540137808910723087592203369283132294201197778386081881269406755897153430287556137329589689914540231974465647924240001064264982963215700818900721820789411726051844848468270979275330336653244703767962537495323363535898947402909935069600038898632827424103457266104270660128544054807162111620687541407989407592415810881391077103322884084771527454220584289367215568376111092243259278085053099852136426613071296021834897632089624807752246216580889131624197526408734849681311046624020651204314583005505893361706465897326024558229424203664819792032301921880444445112394347574872471918691253508731652768232723367307639398074259736694692641300500026022024792855752537524104471768789086439642069554740758444924988180871279230847041078494618227809059168930961351229755501785334699283153732336345360756618828932264750375997653939005535271519467909258721335498919436246814727692924019751210050680737423754325003524660131120425073077599675533808728296413266375591241047244594846815693143833410862040872292141072364247886563498440788692947154672330652490690979049570570134530620545534842840563358695513411684021597663753087515561519458304011491811214074159647710428384709054647297565607251668744379463943356212558838292018432330094848527353378006733620405174944460456541652316806540471552773329654558974799236531095120290536907968716992812252290780602897425157203572438514041636080458487478406870815452929056434039755407268147305450844485878323051299379043103098443877992932727354413933537272941267498104296038647891355982874656145355001895716808270180558383184486498959282944607079748867637776493080738664452265915089452472286397990923415464032598256925910843310663225938729066548640809576432097434708209854491274494880684381363630723726619975864035918874873653435140758510699395489947686323172859921070416604087345609345491444482566706966737533676282937975023822116535800783790169808389659589043305369911589335065907459098446300914498710409707756279517529626979923609739448733920281725650091387920632409405132428)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8615833542823565050775150080,302790409756201349773060059964313515115591867906,2529435344557651205417638598729455035971168517594629,4331966777151479587148907540714623180297,123125231877737225752,8369199392813455730207989294,8451637450077722649916710455,69909260629505039908664060517957,24015403003335005581428613681815113,49983776694267837962003052808898025328976991566852881620705318047080963659043380810,320709557613929532589255295683715988437328501336725578860125145095841378680022919618423688627866451067728069512865523264747181362775170657,93546855044315597540702737833491699019317717769826,11107083394542825270492648940867876836627979876,69907498015659915682935819312745,69235817621356081910089396625005,70580937397474190655024633323123,2221485593217756065636497792787388205637237,70580937397621764607614309736067,297767761025215142440395098633961217668,271177359656683338692977124710313369221,302790409756199321462746027604720534849541217929,171016477228976841759180617838366397257465014099596,2221512845718262144488152022644055622819489,37484250253795169709482208823320226,32453915544714886650755825289895588,528804429267223776993679060678844159,13364714111732348604591701054101844184423554263557134720777,10036544168537715560510998641514670893596417803,15962313559826650377801191084206562420294692053431230060752171391134439964909733124449486648579410266005295,29856974723795912049418941108756295,13462662123126825256715178291795331730530990518721791663955,571981239380907124070797056713507208511205337101597594016159356769233913257483446936871901707575087536257227096161357245030386,166441856433333343310971592098809519270786835087879590486004,10147658685951011437508997671494809916652847285044062448073335947954949695109035160235424769864186669121609722,1807715524806556623569712538094175615590396,167520733303603001931227887930215594612841360033906902015999]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 34192122763427543700284287474557834848430611772560319738238795922865242343003929579948080394626943264736680919014326845356748745751686756393144079431906684135847025825014958742431860434177901761440258320659742854882161202851669093132139141806830496670900014202491284762467135236971327135828688939714992894987765223417665690858045219830115731374834305566507139223119596652597825807093291822452202741310907807485391421225039545859676522829904249679207825346022103731087760367705108559185123646158288040569003502994480728983022734258039537451633364033773813652117174824466344010298391782340693760275101113197927505661564984747008745109610690130020815328833910000847674231034185474305105674060016445404029047401041078853693227376303415836031000102715248976682955760514928461542514166859666137848088530319427862448913424491829524219061766179830966801267902576289907934024511394738514595695139676263743293336335094093756501686028760535256097962519191447969860495964000446891398455006187455984762534228354688783559788821163075937205634590916526492557176064225100775762673195177032762173326703737166006456997895180671461635020352020300368521420636426621205649640052848856596474254804434342310869877554280334189819057855237031757388522400420735942722610343503158486973952983022849697448371093158825628989620347755709544050994502293979263876378449941495939240815018474906866304619911755147534424851968908839544239684652518908109992599439802196624643900597288433230152113771094027236750795606862399415320733401778258848761851880162885705958172099847499399855182647040472586098022055878735061655617360431316580778263600185897675990034638352223420726961591831747601474531969807616519635828960739583658008750691330579549267573490470018215283791938121477535063089363381824427823432865265185849003280916726427690854490520311073908564336259411740751610372312660179294205092783436859591951792767306290373095384074471096776145715048356016431070827459178597021876223488026590696656958540870726539812630430589255205765749394561432119981053436922409684725340526325030161645357763347159310078535417711021284008622704602930070070892888772294241508475290668667012603817834381226937552242935604754999427050479107470665048470017537378549596716087445023538671220107319094265116847755743069236728378641770086162267271596636936879438887251989540733328234274667229723053254921971130895672617847009596148037489217488148456596605021817175813780198615245391416098204760065849792030789337059525453911098318460324679106453858180760659970647766710975263548722788697868205309115367974696104386332409040372975658058458898556755465422326141733922479141604724828236484361682816244844564208990565360698801592070906768506653173643251595067062979659834780805939236183878777914672285079353579340029741445325021240173222266390038968203554577395259718258189886796096768359480041845980934187250646890310749614592221221690194074250387298307099329693034592431575521292084161570027608534495011928269420473)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [766329988865945770550812993391944846156845737807978569,40891873363220765287727499201749066,8507037007568299095548764235,673541077636455971288168831961857097387327856537509965,80390663881311664796666471794736194827880965709904,1017796322570415821774185911929627829851608266529939537,364887933359519907732695522460077662290,297767761025215142292821146044284805229,578199712603116866558250497722917004,68297883191452541133802219690258592717845600927767585813012630,35977482434556397132400526019354019118555298,40242836255903469238386615511425381,1508699382626204477848403088846902719406072000389325158,362234426592839871549865009257445630311,1040427758363169056527750053056441887427655398996171410963164252798422520349001326031817637043767189468039681778024,8615837084598515163938791785,37212286064288032692953225855205247503409516,1050648615683400778301620108393380505809058868698493114243022802503975437177319922737053834253153907627587799196014,1057562725047086943324526739270328314017652878122479207942385067124166260547257329994610964104398666689313815765361,559878120757253355600389289494290812,120895461284068984660774471970052672022940825942630409384673227975396906387743988978046436189885068069635727758,128656660600579386656065489879754934230596401865975872707401228607882253400427421568555378973609733392936575387,2480176932252463298390207553230790958544143329108383,4601143073355558255924246935057416069537,570896480361783624690214555511234980,2497266305552110165917420495691206671010538245431719,297767842768886324823196555219233153448,29856945022911246220119567628673450,297767274564311812705121484557294510508,3644650234838350151290476470701,1071090330323868324579932054238123870472970297483770990294474150114292335005009923753775022149759859683119369134515,8139956759090802882737732102197929278317417122837342607928026593624959112503689924535201470518125895419226829006938550,32454083909400065099852209962852792,334986226591504511008185324701949403578,12163225639456806666106807687321028589210034975736367391164,32453915531416259787036347383128511,2221506865165955644604127327856961644143042,29856964829951874786206165306417604,37731538859414920546844312991114091177583396846550507144519152937988218668433182506112069180016355706051502383565,1047464300103203888180731228465423479401918365742483935989984276474837514190512034575449563551204066594196844618202,3529947660197702434648580189718138783650405452384116077739118192073449233316110163242032652750954830412061631080677979097771619444650549072646447806030595893389368421841633598874111]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1894359794088897832941050304330728099942336586251368586213292266509667802166818331991951465886563589706512098230891800883471108049233106673386329345265456217251549447304602700476986435977973807253015133315240133359502641306905456213605566217396673393008136254817603393430519253523136734999120557803797450235875847207561820536692475093485600727035751563372865959486516695063009686393095642753953409844206365279961216594484776438317187439358595586348322477842558107547985293858518800285983107651642602477239215261946689980847129910746356544608638187856138560491223798343560375597979616664522264121084421503347603149369256472922215186404390166090771976385871001341405929819288754818014479690839340244946545007049461481272152691015957929112810119158170515899816400317586127903787035119484629214651746236753291942876268943001511437179241420531569528789129575550124721764859097161631651607535434716833045896492319758718937452347266349628527465144056717948928050068912419495816142834627084397701763269462124243380301280436144294064431896992503938995067444769575399788918330931512342685419826821670718604491261079877923688365214419652786755111450760062321786579625046489390490069516790899176727472697471543042395629325510614529096014177963660917220889130256549400402518457102760895057690861062364300887033706514231938540100164822138578140186347865762412947206473265442642811349422483234100268814896946888113794446080531956697472841301966351084345429575022780378105844542042879398875861623688654697873936357028573638613022492557737812343184479281084673611929966652313876353502410963108014587386414681072546136934019668984582464930999324234677645882990241907032335428531362537035742523999058453930507003802597797301761308599938556860544381250752996004751215707680161765688602822466644810556529181042191576348688107815612836138420599412404036782946271484263156187761916647097016409725842954347168687516522514764617464441470125951930988285745866740504885059314703282360724538279347152054324089835521801657490068517620228626518861535375427082191620506290461450210370485861134993593963271591087561633167944643293848878751423687299470483181786634166218563897559093520162215138848086604316049809588069317722548249607655205039485659887699138742747108129853773730509013096137193651690467978808412489780445271134497175728498848751583701585417924453301683147888797971053514761220083535396619260021185393532999757174238429394676627299425189665237923149704774416559916992353260961793184000436953253937742606156852288032231026328981920583751831014128146851583382768903501277934907147422184752500070133613155607981927440314074688904204498996719530256892659096889488802932601107119203687839442771441608507836772514233427209399365006642208032829605075674264395028903597687479791548477019518003312568118115441759850692252083741905717673435899601811059893892950010044014318625764339939812693099087925039432272492174008275711315682727191199652412715197400175254986026681830103674206815500138204580)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29856974723800339790471362243764781,1631358829650352800327723979126577397204865651989127751,2931567749430542671314674819784,2439314162932590058354257566241443509445333,4736724327756878534389499069343697642209,173989520266925563865369741622539112487725085445991716896765748057359402798323928906447886236974010703215186573720450978673697511,4824324571458805870954524002591654363860915151273315313173371651324091504652428940588830941981221127501665827406388097632838984426,8690642723121028798509456431932888534553273212701886932058528825440350855827133702726726130224293373923403801391375083,8580824120582029769497996543429207267027087795019109641595821110822581532979250484179982722566251078067931445844878060,368942857983463331987627281093364421298734516626608949098060676940997188986110478609357683080691242280112284868493474936496693997,375035149791834263075568132572194439201793094184807764814988000238246112758144323972482626844103658345267685478516090206628717294,368943106131682348102526690444925674764550707890478013610192778909930996690444986375089843641493462919788055212263410056246174447,366235420883517489841219645343223444585413562309056317736002857444487030569541055102589868635532389113052321607808914380631941872,373681555315970850059814019372904577578040712657965981390025141474457937402026866101964799901925342081575589020058777488571081457,370973621919586975683607564919641093933087375812675221003703118040080163576788427063732664335162047635164085071834346693207368434,373681307167751833944914610021343324112224521394096916877893039505524129697692358336232639341123121441899818676288842368821601011,379773598976122765032855461500173342015283098952295732594820362802773053469726203699357583104535537507055219286311457638953624308,1071090330323864222717170143529127424168778703962909456419274293598054830137269167654768155952713325834709923635957,8663553843824311616195173447678266665737447500679841014550323834547218313086173789935527578135487327805386458501587702,69610099752657686854724193338500276134283403291215484998466934456771027440148126529964867562709470529908680463655735763703,1037271317131926493130026523026810150092652417292844529887183468382001291149988568388522256182971205055195144889083,570245937184853584956636539107447742120215031144315024820197641536752161203717607251532344870384373263113035399498061190374143,980154761518861400133289455318889110726843886222785247976126875999271595498045813614799606865520211149647610225408,70980021319674951453297854340834977949922530416967170409848324197537503632231822176560119768577192061576313247272074846977,4594201648685261570,570911811031785120832593610996785925,319035490642062548138483437298894512902,1631355905219590851800692045249471660308529923434652423,4446990142873217510803502801673,127005341597066535167705698835137431633222875073774710298310164643523668929643712506744965615370442898617246474,127812653109895040339792707790283766236383265949961945253865795914987865782026859159185612146065207140284474123,3644646609242095474844290687756,69610100987427435173894751233673594702245246233040898327896998270374132464837321082795574156416956755689945578565334573850,24577643051377483257610922294013580623304497706848291845339604407443059309182016431369981517356894319058115581217718987295984461985981214,373681637937877570374458564145374912967420975919537501633018781505908042783835692253478110814648494716000723356268305882927964999,1038482426398829167846216,4391781955832158745288043059783068132170,300738741176666288055924442641004359240850187083,362235157135993127840170233060392805196,36347989610424589054654002088649549,291121621600943313329644225852143149902,291119349317379750798204060474693231439,30506536734620435123429530490544976,297767842471780715394705284837880636241,29856974733472189069246165207655250,1393934830928694497194470436540588578841427,1050918240397635589228058185174552110179156,35536663515717579442617106156462933,9813313462074177831624325170201833363219522390,362233209648263652449639572424784388952,32453915548341516769867291525784409,80390663881311665040075196497036445228904984978266,93546141218987520819191039232415142353119843459931,3735443802899895044956975067483499771355669805160090991212077330854906504267178844,1017130215942052630673462823482442123854133128998706115311077119228064110106906734417102460472532723775201408557919,126764632968600560480,69017936546041208619382311560033,3347538578714851589891679167331,4536115777825319220749055140709,362234994638950804198923845641690588007,26773998929514030035090420015407977,2874825740861632717858489833845911640449899,2945651004599344926335928168654102345720684,3005540701177430095905482099562093550936942,29856964820279730287415812662141808,1017796328190263517451947144930920323470850181652652914,1354653332502006591872085179275127221131843736319534681439708022,528804409451706941114944800006710135,39149222196315193482619665715509653485935614775267212193740731302486559042174494666549980322435507834967520660126548695539048465408889,24621389435347596529836554104179475899935204219,4912451969686253803995791795070,8533844848983805534306935680,2559611267448646581803184296774040098170668655880443951347697918160282381060571890626338461748729389991403768122842018591954282040515186762637,71879657775652450813849499327161869986905785445150197395770908753332300952341533486397038751226636344688773782050007262096,8691662554417304408201620308823217440725791088829277560099301000380935398710057917375586713058393311708937438267286422,1071090330341788469768079270934507781219744969330109507441782239605928673583326668676215509088730103142469249115035,40891873363220322565889516012086172,1071090330323864222717170143529127424168779145728600481867666210291759433162211365637758238486507773052303035179937,40242836246231619959664590447879075,71879655312726707025409664044109791391094273743635524752778058582046553778858011244308489832001902256185013145905083294634,64987074406975823450524826575787,3066848886335855066408721848413784642516048249306179862611593155786550836365676153550321228009538360957260400430649622374333116687279,308777484752366908594428822798686477779825959856,2532110859325366652578942096790436201521411185884400406283528648225009536686086117946647340713639594554784202820627309491,2223853053441093189425435835884529854751378008579257649526793864846654938361522931784439990065159077635618744751071414915633791476671,70296009878328202652421850787582697261736471890328955577124266819584428937423741469711269169829205862998980378179999474626,20743052160828173788267530248976413230272014924866248459304308915759723793637793570910528720734836215793796174447663929992134,71879659007115891579729187814191990935547772356244314083828320543362221748823075216487031780126973832653581971653579088840,8774372136760224264712161125908431012868391289929301955649455087083987954753813409529273227133862949102147664858948554,70971833087706938807595054527437854646468889097692457298630386096229535106869439956137409315503660041796469325015774503883,24978201354536402393896881094274120902263284686,2464382518668588766438062212812398433922353744421839,300827944157460410707035165669230357955949470673,4671454717468771147471214582872749446962318261653320179659555038298381843096883065829660923103188078641426550776402122988727673812,126767874299082417114,528966856911151443292962202398598108,170692863589494983317625248742823443947468028680341255764286645463173824760965878980420012473348036485219370375279226056012488911177919240986519774181,51428221709610096115552747001339619613678967011858399815443438,66674807898900354950767069579271078060572912830404001281061223435995446444722639407789812920987507565935366220201695749105,20968246186998037132737528975792562657164926700925902767289440654078843560047933753710991784224751127933345879757833902985533779633190274966070269,8665784696443007611333328888143073412555377969976471109506327351130282318253223400780310565730180303427498444629058559]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 362303357054662458202635850610904027137380086265823719613209882365138236379942256895827541533430325493951718273383409916698084179108804651273881484906730808430094991412945969879138817153990116621802179089389294180057398652469217230628722134940663773711783240872339026040957131017068196750066155229852855369574819348436062747160849532815980865187949656407556862409094897512485504956397475017511829583131215716405526136712035923286764119701070916852046897230313882965908278227578022263869919522275248449368077211118480727819740179303947459049094832284676378742976605904927211960505970629087732465100163421618803619496762879424155852616214799980057320781082943857650068499438339550357161429581383178153667514138377819269256565216904811100479926536513344515212640812208059010197085712506401350912214388242682614971067640479314978473764116880510585283298230239583984872079588017764440406489506277223917943643102290087686668911058484888064160412118872052461301395951773682872559406494534670103165309327053457502345183255996629014301973266469782065538613610028992764435599911477381521986902148469835514947182845724071557421487263614173810709329996444037734427083584242907231434318863806594762091520096651119004674460967585710867957545813474783285528196063817799322815197724313811246220918875314195406386105239025638305051061446790996269241312790731437447967852619423669196313703030829993045105032851153279032292714719443946325060671957585922713022792221912703081459343603142684672356737994697709398160966641557124541911918526519966231366895913042920693806257977638104459926378454025078509619156503849820244803420604755910652266664960027037772883844600317084750685811889783324965761944959021546071633526794146735522703118717655189534449702101137267096683454045454065479106568752847239919145691949351007996452587307957593548442673782559430357216740985905946030498145993323533292577526611135546737175883830648581256439785313459816240791924245738188662921028490143606025573845875885147312444883622409958868601680210845217169721777506546300206340299895482898796454477892127706605595776602845781149605551984485723914513083976874071924267228241226192856897868590232587597310855230333479984051510223729085687666308429505933999576999928435066223803315001401480579658556638020269644582386453556524962759028383142084155766493872848058230145552033515683128517536014711266049738848430728123714393057692091318202388156105954961879199766214501574371735091071924799915679435767983112061973811855727667477303485425773404832454923682948919059009376432220713710297307125371661535540885161836885170184678983975556173431098066296223713268316369783608582798712343354105841025268945999329583556514598903704944401873860376407058512478371292578530389568763187528634345556233674384685936263131925606766391541361142478683981547139511152283231535599603318942712004220833476190322316545056824875923562771040878827143126961243699290571377306086868971983637064050324212169220040608157356118965101494937080663803691855980813381387457962410483394438888835963730339863437143256014304493259843928399497294981465773492168142557282282181518355252114034774207704461838187006799819078125447985497443586158743985568110838292931580805888)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37731171899637729167105444642223575657564817909505585950433663181546682867402014569167277586999872781677293052985,294727873667317061007813332073016383217040729158,52380568910691007888999754671003787309794622044718014508877176527284260885035944497353873279858150300594139768049745539981757911898610329318392575665230,1403140793052172222803312490516197845154049431756830543731030740589673346437426016759157919590584332040200987673840235982141178094729,24760162352000415245012528088633211866158469421788272530745304360013801562612412140342632346777583724217261463399369345432678832460113039,1060869473037234960755548880851182682440585108824112017845106656042120423612774435828522617665425732199775517910160,11630811622595890988304515825686343526014384883419198289329810178381903362526503804200462450107824116775706794941918763698785910110921911,69691375927707477293315879183558,309096015041242315514020547030625494988576017139499234677138446545265194232384993804573382865532885339030165081138378,1071212344503995057447341833975056928734090455037479587953319471890583883495755246006887409201849601721339668964555,39516462838838555129425053169155869455630315891109897062168482106453799487868706343541515059016443044556757058996853106710291710846157,71879662700903482286524809833576315462877252296632740753262540722940545344082612624326193166542499272287819095925726487762,8775354541516768890246720207199990379726526347078593877137084045441493363722803202442431655842885380568720303563318489,4450267987646695043695810570435403293926,737268005475826293978226111808076953427537776096138680070784689393,20742921001394936689467552703625215444207460006987512974066473398215121163496817384579746697777163254445296775461838862263540,11010178381725551038460144660317675635588444486701069477113,71879662700903629101798948301598840461407734913702490536442044513671215804172599726024553985409182563134365185352715576576,24309140885626566414948165253199162035877815553,10797845100376605116491685508957734624346905465936059520838721971462,71879655311524106425673281167828665501580949112474693000724673320729011915125042172841985437300558363792554179568861291786,1631361387635002802742304345586505555779840617553241359,82218968202892583898094627644494940872983890994449,71879662700903225410200329461211406629822093901758482981740462880985387664332623087036487513883673539448115775305618138391,1071090330323864222717170143529127424168778703962909453406265460612448063496090244515088276223582712491973357446479,4823762178032802832933315366814597438936940643674896691488365407509639559716060678324910196583864205453633501647608371434588579252,8358188295563679028827097273023267577905456063602156799350317604216699857476596741823260111130993053832276249050981813,8359164087264713814927326524438104705597493438720806943153258554164618243490290829293173682150685151825920725967021494,309095563882491048098095475382082377860429412322264886184300596289310293597927486852362550795625668907675363410290103,45036969968684488676263042731482170490558016426933260117996505690875772206909417683968335667653327965088355435287630454039992,68258453331945841901824326678450669614844925639258400483973949195504749352297356292674871202988228395552613876727583712697,45698025937474737275214958039514941530386421109897541337281154486150177998145729029793524878093043249935946647312653812344250,8579824580436797480734033622350822680452652707419739787562936811834090781050075426682807573059965626167975164470470075,374358228631133698299563680825702147579000565530489403267124344462422365244846803197772635615336624943334219109293600175951029692,8415808078533438019402815682824257818863969612970496145917755632332153742009880645585650850133743737064308110755210685,37731153544924098125535043011242378407638522309687530484771329424262683889406174902310678766091875460779731953086,1047341867726860690011216615825842827266039344062563405492776332067931403449680009394094597488045093253796082066879,8332330728997295148836302334667125691414896817923620012498483618353897484838152051529194877487226236150797611317700032,44706441984289364376787085077465784970643814085451119508354181293238569311291262011055741062433470322664559829275118774887873,45367497953079612975739000385498556010472218768415400727638830088512975102527573356880930272873185607512151041300142133192130,309093760201832277336927802509095531786770988314683245022227715378321739357655818692681549483206889003017224558060995,5578372306820646640040888432566125400010238609244920504221279277189656105840637302988289669832671785046744130753627530692,8774371986013095714139762931091652045988796918912696008305803776488483226711049824311176002047103996254592055346570693,68477996388829160810531813640031557264529463570372254486584835000386906335051788308969933008742451314553799236898823185862,8359130418558247169254171500847750517896585752399271692910445339758981383156372718394628049432215414248936822219580871,68942213587457369642027597117020980119500658622107325698662568915734028737662870923940675324044850490598428266426490004936,4626618927004323142073232019057349310859156765028031750286998723961769539282700044213124329193048988789391255372662117868012414409,8358188295563679027186659229436506079442337444874494381277412851323918818667150632839252440740473260899708928102868426,37731447119471647975686837940731011907997713497304286144168511692207409298147145187344245989226245996759679608267,71879655312726560228053483780508079567137089670491042465765733094531144892549533193700664960353972250965555755521211999694,23238612482852622938003934053403255117115991504,36348098561237599620256055368361425,2967432401262328458466435182585465026749907,71887704404105370795942060136021677536831295250908643636603800152558357797965565682611621844863540055119400986032182765014,8774371986013095715506794634081034498743850129994202877372915458495576964947116784900200909370077934441211094674548188,29856964829951874786206165037917661,297767842768954025997260547760104416734,32453598575241921600385743707186655,135573317091,39516429670107445274082330371668649713737057589073251305220537651953214283781649771475292926641305732499025507549464841183257304344041,71879662700903629070441975098428385760622449860187491237397669260028399012463645869879865300637129483821274401255960192494,3961619713264771834852264879599,2651894890952785764539457326702625763003980276061693705053669994628424013568718387286000586019203668717401977319692754300236449970022829368821,23238046252994715483979563881520789284945241594,40242836246231619887554211526125052,3066848886335855077492340138819802205144378371887657162161126757239293265182935558445542266335225145332453311756572650210248800445949,124242715843538027032708391715199964525529613313535]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10427709292575024829710437033936388978830769818301010213722289344868965323089978181702396566831204422575903556140927730935014270954206647932604928999968747880454585726622238089720385211967199802226878827257640775934120521013293664555082688609860192120037693825330195151865355923268927973795353187560775048029751098010690510714567177088228057696262644653041038560892630392754028046824373559140144010264742271564475242756800694695252962837420638463657999867653052819576809268548896626260256597773628751511597339988812594712874191740374932858170644181887852873920604577034810517149265495612400073438716979119332548444486351429864823899129286676426027244148974395955021860839824833242108111827304030067289183102270563984243497683122395959936452184795087877221249255752005432903781211306760854490994469460314550516836808624964525937528071223713945467146684688468183353452895063591689418018253122780431335231018202006732698370879299393828975163651201774324400570946801751713786936776378564174591988702194102046516702620625326758242963265307534000837395217937923963745735755722954439304654484550505822038175012702286239858662862581092812000670878808120310114816183998943357997027844443449639357601933352988248125711590871736148849538205261124988910129991772888704993549033819240720485263179617665612254190751531862315883444076737171450369677435853008467526318875117568010038254208929005717419469512281743212929783073248489278953411944898506874983138950725142212940632666373763209541039945098208496228236566514519288524471114819108423349076154660530561220969502787631157196630115442857601420979991122904160637682522269699209648160365011766926983642599336284522545750901657585865191343059433916552742538118437396324223401395840392614335227980940978013079073855088112918193929841130413801495473112250944714889987283239089747257277264523350683997931596223807386162907016796656883684735118624110721760693203289187300361281702569442380536058869054000548943904761846409213103295305968021451370870193887569051032996462068131601083567916846838368301817223050631792635515202804832018930845703616701643773414805521634224721323816698318395601679785260530500838931411864811464339642823012691082891878001193305524942996729380548920807200962741570149860829585919269794847021649532606438625433355685800954148300105315978391727613738848703409346356042100614517161572145164778338162223182332011154175276107033495009188524377149872168895489674667340042956163663733876188123276857813819571681103020304306142206543492004820624406002656135198704161602925232893514782683606000530220426839731942071431484950565810622239190897814966359467553389782680396945418496928001795399605686239302598618278527120424409807415720208356712218429992871241573671722605754893944162488902165029880422646635879944147704096064771895843756070679519907616154874173385428365280704292580738819634606306773555689657756980798991555491059868324868144075231891276696229101784368067570197907601272364023576930338815445881294325878219869394350111923347620520202999144262968755383859547312695159088027694239501291510)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [40891863462119040783928672781084174,297767842154857184562405401256725063183,196734181878692968323995854476166866448,2651891302186589970350931559281142560211016745323952288879471719587196935221586251748319833435449290050870719749830734972914983605150712702536,71879657775652450813850593219595975274111868231194052082692950525461118988578989230634980350705972200278425065890617861744,8774412569269329299025012471206385338094650970072995879666751991222511393802945295549037661360931059404634939558307706,71879655309419280076792281626956692347516573331293289032897442003823329696491513990297429632778591382551619515158410405760,39520683443632312239320911983766307043316974883992921523279513374573858484804090781932266188295919337938114306153386051987424927655818,71879656544339757176522023943441866857417831795279739896068983889245629084803008347225730483827108414080161756653870491596,8774371986013095712499057815790611858790644189562878146658390027034346815003780446174240727070744756800128003738806228,323753438770235902086431475049708903414779015861567915117260721369982506028202062670761815912306781569993679517724751021718213733623375842,306806253586192649344465168672368472305243039718,11944444393510300062106168334400040971117588610939281306655184233642295472424120775451555016705427840764985658176750556227777686828546436100239294148034799615]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 16233400705446582990702247842668597593871670579186677141695346378353300093272045935680787877887082832883205836193228179498619832934191644810118536888927555454293337734356209690801165825414801936546939199381578902389727974758756303360858385997257815473389421395574749681047842490047108920888810113910128592904658555880662206048752450772943667799085091599821080327101580740125037201592660436357657814763261009698366888973381882489738001265945391900616143363372062198257515176645840179142216071959012841159868887918756482152519638050663956094959022645938315129084446182316212433283178180086502589374260015104621783462596114158496131553561542707537484567662728271418934683304901705376005841592889016359228456372584224965153038856624794480915101080266512792819863822547525087503247663086593264934379425152961789138223365859866844568528650921260417766856254985557544305144222204014130633438741207070409739272397098548893877076040843767425640989814584305862377620973683416509527098609589494911959492895138540210123787526351916095722954283349218745715610581675021844843015018037712102905899285573767700882188984324411360662512711637806248721618238071024500218353974687405519624446339694695841084411534871882114828675773098167532088309895576869766078495897310066473164387706824963282347870315616111562735319107924736500647520179679169192977765472895978871212794240139204521462321094635557973029862777566910999230905414915282961708874034050738588251192939139087984352829037591101871816108129267249745878360322180698899658755501584139275008476115459014651173203198179118994146444677965866656272907076204992259479472491742850534422529442343492657643655020575136151757407191001547088965015534502181479686069196544166339742366368171667235071915965235755204933686227727899249265146528749743331742317510141276682211338331280661759099216572424515257708962997294190734788272997366840169908821879244963716719401273450090048213886372692378318511916900901118935082431978375770269351515731774440812534667944901619625338415978188256749279776024957340358263349478958273131949217931255293204900348187352413111652029611494416260436199616279010882586312874143003775449073619644626042060911025315182649206752405114345207114574400860816270319235628720764697703199302835600374360152792772396559088386661196480479192502555900328858123405220113195161478722548954822512770231606989561236861953656827605985708228851013416286925052679206186213708756115690415392360455666476503050455939495513000261167577108715250475410714325967910117902580582739616477443331634694524420493928003027833953622711817767444789157563502816593523010260063586105616441274079830084379028469714391152924105781245548294147361805545952952244224233744138316021381736177439093001418746360602038210765982305169333852287404388203736240918304856884045)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1071090330323864222717170143529127424168779808296249773761789804028322211756654800944219566843617068654628519913588,421298184194587921014621391583066763500021925820680223272388241632,61953526470346557624762171866404014497086902392284214063353428917496490288,51428221709605346413512147280047970172886074761875486157056317,32454242386276832561976093020760416,23238743153941193464983007203697155086535993803,1071090330370905151416390725671754530867134744945690898905832683559628531895855963001557601378681510555000141621714,294727699442745197487320038825217378151716465107,71880025938147848401647864979012091933744878955488884081982123554203362240480302168272684648529262251336282021962939738596,71879966835138553809929046260078764791946190999080050953718855515757932415493349148654041427130230986060243465041910802926,588840607623075201299840947087198682901240755989233913424700955600031848899453184746911219912676560811679047242069345663298041,316376628754707799060971091559032138234,39516424254323768780194829507015675206302408940346689193338136271407205618661284774440547171772978429505625628710425622738493939755519]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 698737728079699545927012349651064234261858073708993760777637318610899208401595042192787297081575272785884574935786676088682138913588667647540351768997402523077255141037556216442520146031458183029795067713365754002869099203804966214936930491190966086278747649178009320407565318681217946383876109767172884180192055279303575909242789042103079279905915498546141369172323410317280594419920625595734787522962532649581694193526389848574864777032212710725009672855781504408976479867550191178254457571264096094384278246883635200109520109184814775929814278644047456972893343344478885763848376637724354020151629508106705791936314746564622585963572723490644291799942219594814793667060347260905050460758800078146423027081054821312040539360575908249962182975720619067889040160798880968013251339207859055617922394551838480263647909210202116243601436382988487317320722439921729446407447865763780871473506366799128383164491402336828119428968917304609917009507843668556211517111586112567136279897423747864440135651570879270305002868998037245995965744891401895353155399942582019711174717798419172787206814988756679455492891182954408278866293132040968387879365228054129386923795112353028601156874816837652437922275896663307457778450458823079663204002385002046359129273036040666936421900546338197503826301772061806254264964254886424878220492971075602904809400202612863837509940822555171510208866397942575185449033173077283882260103607891684518709935935574699155966758277065469891517194338884752189639170900309849262514012728369160786175867274846521854269288192424981883764736887385940664659896956255944797104889609864686656940459515785207818697967354165191628237777356247709351785925935898295284989439027907306365357241993781436431434555274371846142504836106862020171500524855758676347689566606955056027320103352630802051975271614613534306762316121583104469185877702615035514718033540741542975459421716339643513458339176568084309380102124248152000265968456832793554444821979039670268808918151700574843945216453144996575437204185689239341557426929350283779168116716348979552633474340060579969133065308566103714707149715460167548154102951577055812648706337139819981142769000301534349473670912018482817862484589259482158584677495874686765858371811972034790126164724579714387750429632384193261725234039751189019751234214864976350027634366764549259722304346151060837996880239523804885521200232007204430501959553048518999202543675021862501314860160920517016673818967818754245416312293959896775691434342988188996646782012174791823822805829269068568504070193358522523994051732755510712235329771511130739185669243874291686785105462415484461498398526334851519223005519999803564523791090760339735435965504630536191578585769666548820803387430753926397135737103335492976903552751436409392185871103788339800)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [334986226591504510713091495715822905881,130748331338362331874654558536270437520602869136097345092249909629403127063420119713515235894046168019074394820,68014217537519886867617266934269830253375667786109643833283774298512451978267635133834829176586150601376585521713433914055,557336846411164882994439894582973389688778735072654239246911383907059057229829457158698345767626258413571047171691592414243531,69610099755814238225426211070739807411964496688512232737691911394446591318511293862483203224072601110055093983279539399381,8497326629963096539883324382141146989048267003322202758601920072518951301091003141965158953088800334045036287115766495,69610103450203569577101915104423718780375179374264289607957543703325119965752552498260492638210784069898552873493102439144,570245997723576787499538041967903650655845227546285518924394444127335128426672243672620925341265583835629308232401883809032938,19778852790993796056203473504490437561489668106012961516,1037271317167763229223893184025200866270082694850802865281474445895064776429386642059779531075036453764982242388718,61956114658142119163457382370903975180110456426310413240167941557070506742,40242836246231324685605844165339895,329669314529127011824483075406943398648,8497326630330056318441735823998878332296600915726968603115879128458911110454892254652028618526982256405584641253288702,4671475706086573543007114046359754334047432534694691294610779530776062898548448497780145806252462248871866333314828953102588160784,69618122989626482362402071157037056750682670235316332017166510242535591957597158620239623292872609899864139080066140318485,5578372306820646640040888432574273543915576553589994286974916789833861979415301047990834231630089310245797477578361121559,40891873370475058345429379814435609,70971833088759251016578083098681177932934973836216500433220533514547310568512305457835832269081578234408669633023513307982,319664715860461254131429135569374972991441212843297853194164994266563832368950091710233936171120517742750148831754083254685349128693721942,37386848082690990951818359816838647996697861561958071831995763651144220050295946487968895683160332835057852480161450765509659784751977,766318296094605451030053127822903878407445277968182131,297767842154857184562405385863562275700,271180036964486969688920021700193299319,297767842154857184857697454617018772344,294727530658701816853314156427919849426086112123,19515430274067344675465523770078930701106212516487342973,2439314162932590055935668003166453462215550,8358188295563679025819360483252344588796511546044105880561458760737465186403402019807384684891602943690700061824625537,8774372437392076608853660621849608268499483930205456460271783340852426568417661612666334510654378015976298721788930946,129500668091263732972338271969226102224809537781989800160936661300776641018827983977925145801154259645588679556,169927083291389162438055474437384219548578966322318196048566682704711296728780032513231940523383179658015356707254934715685251979,93547479535968531620731754838656181510778814213007,37731538859410818684082406260825115999949908966970647247704065943887668195340733381298917365351430441709894478741,36348613544293942338454814940212118,36195386763324220897231739336984638747229628977746027546735150485293472785345721956239545018141535025415036574702848220179352,2439312173633945272344174482106995913534362,82973918217932725747861639137076391745401636706700261275756288921616288141297576559819008550680889379933567167431,3022576217216848880135227124045411727777994498970196882898069272207103933547370949142601061011857547315266084928410968722600385162205,4473793694201388457181254736840213472073664502580870765918889864513540404586346204450029725938096573180438907192579286089938873343]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2598338581938762328648889457214830505077262708704408462512561953962300707229567511048888804741577822617898097735750399699702015073612885743847248628218231850091332004524552066458505318705599528879115414329220532438164039392757441564186673192132099642148394204020189414579025229319936971248640109333623964862652583800557896868924746299283617419364830269569223143288212218283182993624760146894293778353864786884575230976224002516559217994314344459260388548762489081071186929444684433189514537822930038317111169976214259448208754467998138711384944519599640720891579948850422120171960318298523887226015106175804178531958528293248128033676647832195174574036629076527963930172540369577630262033414690729607417152198335337552529848159346098677533346821205486366679705626625681416963858244028761585735521894906380500645611292124323306072245265772754275914875228944408392063529814085853358074904832750164839167495159693340550685620666094952472003047019493074953977724804756041378212420307216244019619778507972692646057455105108423205745355644608736968270969138351727790779783113625657476796713538757127141721018889858209671215513184802583706777490522604534560059933231962358895089277144559067649941947921166584749294172464455829268258155947952399715027001532584281364169021997730409992507260074046320724005109856315081045066076001595579759403713674322611382816730046533067217964939750445311037526200903355532282327838700203489895419944997932198749265449787585719405055608939449404506449281113951874083189072280636460105702675414232065813343416809134730173265855435914523122130846266924041288896004526379364262179109763734558255424027959332536838879101221738866086043267696244471006766315934261943403306938691984039501875234397645995705147697692081866955372883871287154894149573194191456881514035805337558557303533405392313482541963913268826461810263641551658557858099641002081661861931636056320211508181781246282723099482290001120476854771013575889025714266591880270230639518863386879604012133124436332847314915761731940258053892684164278869025612000189869821075185611802542539741107603700037695048889977103058389185153944378411119874903108201468986021181050148881508323242205215753750957411439677136382861475892520192179338560976043930351177907481023747702562186246302078118471130563667581179383311612223866537171729313548526722221915747874233464936218493882603612540564400160911142787181514359543128408930415885080325098140081159270178058318255136386921460401526810889780900567330182760612301032993216954766183475833474148322957299034960553141994136023429809607343061916000214504710988827049886734030059078518635289609219482323700879969206616441168560638876201189601459021249617989657343504129771523876223681205781246125148791033163413705771361360769578597766639890666529327880224395028318612382287485445394752890798423639195832175985625328628084664579040945114063722015471305792)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [69691372300930018442830211558423,2532120709826915751198744899543922661991028603026173231206967383360989856285445137735631120911583393488553272031517453336,8589247504806682855256206361,2891189866961377399009338745018427251698714,2542211320508136936369205437979959921540114394257655152224370640064692531898724620712182264722895523814594463924039560220,69691377136633296910143003405341,69691375925493147428529279970334,38313243082525698025324901408893797280099359,38313243082525698008399644209923057177963553,38313243082525767351176026633343068502338594,38313243082525767351176027209803820805762083,309093609473020357625354575225215140701758280190972487120953918109954304314525684355891228305572960721682499956223012,2562386379444690082233847684994929257137864842663180774149311078107231792203455610258900357065890930506224410910852754469,2592645887387374839719173521853009802081763664415789495751133125447067294415594481440211081572683093521899645769628101670,21238955110708686995284392287907606504849253594481410533022515664736295440317614744592395668907405632737023932033454452091943,312791306084509853875237264402589948227513660885445861772619370428946477481723558015571860671548329620600262251097129,4605853698745472982068613702693242273523618867136883409113479326407702048689469133450335743780639221368335548,169926008843412544404973736856260494379176681022086937993891096138894839829561119824408073303868543023076956020275523120464506046,570911791224741243513593725497486528,220668398865741643014215740171795967171,26937060402371098808935611470589124,11419293827322253826092536494857314374791703749,70971833086654718287036247876060034009490954263278356423430510296102081799386054710000773103498310006861924930574901947592,309094812348864558830757435447251218096669957199733554161144436052741375067456736697505549140415022412907195953949899,24309206231140994810990037004170356694546492621,204621425512695762023008296170535939904626076265678,41731690124736402764983763982725376097309821404110734627415059377797601434317090218828722996075617426341521885513599271677141,205812744821664355975333882939029344368502075639040896740657396511240543063648372566508388760157794506052482868810298813061718518912786738396,1020286657173300662331464899259380507831908286819722268348457983524196732518114413117239208200728806594332971871453,271180037053622282836773182719180680457,36348613544293647046386061483715976,1327340829335408821950639893583950637168317409481095808576237001,303281490856710632256504158551297989072564945300067895893248053315298424967236201764136956163618653495948224356141165690973433314,4605889540950461313625724835117411229237569758677905409486244263209561168218485828376652425969309085713149416,291781204976894381970596379967417757161,1037271317134167058091226120866839232061556030678978182822954702871564939914929763992077116894323291365908135652842,8136552010708960080250290854169537292505419152230796684803358650631337447823721463896527510937683460981088196847840747,297767599320549958674641280493946940909,455984363227974541746834444926097575203707433429736051248510908497676798275062,271180036964455537027206124799605353976,5009563215322651322102913772228823078371990169935500764460339098854467304745028595884538738336637379403689465,5449914949592745052332191384126823771004930647855810740217956156016756496954017679033982300533781511222177274,6110442550997885647676107801973824809954341364736275703854381741760190285267501303758147643829497708949908987,6147138528853726791861880936298658201007086404562968201834183163190381051284917060687267940679259719934782972,6257226462421250224419200339273158374165321524043045695773587427480953349337164331474628831228545752889404925,6770970152403026243020024219820825848903752081616740667490807327503624073580984928482312987125213906677640702,6917754063826390819763116757120159413114732240923510659410013013224387137650647956198794174524261950617136639]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 6601088066909628484182123166173877706286394822007414469763527167227701081977831085006527796371531862081625013093279875188737946359970015694544064166265699615210493025123804120555803723259364670557775262707467160394572044732319217455347404456666737613784428839684886407797828974861709248890558077462003766062658633641796435422372017956083851163361222561821393674318376470092092259793961411957163042927809620458445478885918280696324472983753903278452664682207424777636662563117232427151312685799367061105157444276431685220422976975559692455125736449530918596110634878227515180255284422116250076152622628345254284412325833620258409102224963078152718753818679896036371671375344712024866197253490796964120189247787229489758752907914822513361572737156147873077831410512706624292445629955452868087020188943225940005023328294086686338034381171477487577774164651954976825350917167878282749482741275943938482866008962199952705738745660183663998951597650203090650114172003224103422265139357776542315254323157465042101241920494946454635781830702413636839354871076300973327663206636566945337875828141593886675606904010892534079841046897282170617337476578196398331113545810712175534474741156054231231689139208895385029764347300714693666926161516026050090629200072565963482077312446941676361375063474742900330347265572273809331190837848260140481466461394903575589552689961960158867469940378333666448210552258322918958488110546001152558049741815870132707332261440453043910709557183606085484151488995387085252404301564238692847526786068106030769459495333390172480819296254350055651241063859242136360045948328701617774913532295061526876441530992922150015571946052859687837769608496687608579086796387343502977336766363968516513113125446541491400074158677213046846898064438669505178601757557842690289380947600641926648744471760930058195656837393122826337520947425318254466847208837025876397227484240550032124934514081447220347035565569526091651194121389012049127649674619712495294246648121120354936836580064321566052691021281224937768305208076697064936053760465546545202041960819613346004563840131418204880850485139262229304394608988657047195633807846791967365567563161528583371591926072373102490549423264032302489253241496321716734603895995702591661186608136606896322135805718947554251669250879320526707837115062546931338306736472313903700783378573861420952857182498540512832716962654712983157159733616176533083292102252893748239968557826551394419156232701983022637459007690531427783752682479945225854507462856201181857761463894119861269708159952070931638291917052254188358148173826334362112319213493832905312160019590346787344617206790839687117544563632531127000319097553013392973288209908772290609702184842069971040011097476421633430628602594800229624261659455906646625869140145933482954944386703896026677755582848153423498897470912749355419819933088455581768604676141946086883763121588011969190241150346290554866633468607940471224685413791586050636073556758099813218332893652831147934925)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [68034172191032973396684429126002938738199080365731489060352907396377580270726185723230856826738666343828368364868626132480,8497327081323677926892323621145473483932517013459996288387771902853823837211821850554827951049718452876877118732086792,1037271317149845271286470750340741328025535140625829701303597249615864863621676307090338243511989433818809385463305,8581055893497394586767828784211683511632395361676707677285269251942933269219323827201283934318612702142298725732691477,309096766336338227843459501044259422138166031065661293918696296852710895647189417904201279164903775369885349723614742,1050918240397635589228058185174551841746531,68944363455812768744855298780085650919879311890221473624651327911373117747394312017642394531882450834632525926548174384786,996467079677526580929101913581822694665878,8581055893350610675344464207468590974333061796582303985589307095232078833127101505217878958164322035682447581146885784,70296009876373793168292362447251720221341399064510822749271730000194137387403785949092923311870395620745403462980345114267,8663553843824311616195173447678266665737447499906845423709780690354525656511146939261003373252404033627183745436069532,124546711080725178507258898835373594432688957405386312933663469407700887606476856792493905726436388162630692509,125354022593553683679345907790519929035849348281573547889219100679165084458860003444934552257131152404297920158,4605853698745673263450780141729342053525257099679146197886949122767838071192854295988660070015716506753675250,8663553843585781040897979477058109620299188752510271976882488982379607529132108724847741469904199780847328428636090355,298430914521246618345520159337830723575,94759238514554410820750421700984618265839349592792053051642383761100260067951135442120207162498668088108368234571153894784356933147834370096452844420008190783487]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 430456515227171341601781193737374957496986050591795529499320735927684381213735351444623971636747799422835919528866455618879981207330746572112031279959976210103264670061588469470303641337224935784588664140374849434409664617633035610738566514032405016984806800054905878316377853978418979637734735384554735110453253772360615151429369593246383980517154403235948161921614449625839585258370681855824701316643581009068921815680204025403259590682597566613679733925804274801526911101351106149906433103250045553904352164943557951787625573120978012461642564791365516207776908984535155688029766695913760315077173808482496717921212287796043681157861123201375362469741559095274876639244847809603768019416288105094493784928194838281511244108676470745457064972500820826674289806600426780411008638448104247144982103455433440726224514385918628816901518037675923070970211858302098681651049272293326523670010735275360872336761872084848842382691023390065480572734679576632532434414089203517447200594043844912822025576423034444800756767398306840106987399827771515801474887817760581545442909875559691919204471070434412736985504107904041026019499544848703265451795133499804845985874899823992293040607610389384395304048330437889794649589653110719687899189690524396425034722824203346420424510831668529606372377931704986849911952912808110100176665785384023304372269544000816220315163420890821338526666835219640576264461262028710908740874180156199798382709373628368497956354953270537494362515706244999458381660295097027793333270001411097691720261429752404206469143103095673145478649479934515927387644592421810194415454018689209811756836509488081737767519886763333927927143584113299768589536317314873661755404811867259593360868199823525388571884365856439645459670995538594118415866554950957615897686189737412810328411568888085229782631484196536849162499074968736637532061537131972960942690773503439709588999225274425447637198182339533224738759354345669414698918761246136928632841915471286012509567420039582469965133481381000940665998456355921911363915888747995746661904983738659659385163072677200393752590396753799818892537405065679758060575795596527533870718741364425505560789894479325287516118404280016656719649436067336365928159802313144957014930218191323672062847828148166124827473366163219385177790402934702310705598733257201965421016620063902758271799709482887324416151146325475625858962297328954576796583379158852927877025318150088217082510849287016493622122312525742616935551724900760430416972594600146646944663957215739258438299241520667546637964170989538325216992621633918166437962357158293008208825631417042518250792511358504261924588276611410629540279634961541547865118720101286243468672807806353862167494615416662139383124845759357372935044752663750540712112951325256180005735055545521197478692418348694681357092355560749679253579444899281369541070321524486967002090998234386238)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4671991164478222961495106902405223752905348389684008723628152496261551892474964283017725954584997489813008027724717426167565627415,1037271317134167058091226120866839232061556030678978182822954702871564939914929763992077116894323291365908135653400,169926008843412544404973736856260494379179665265084470927048377165722139481299613095547296064943191943460573038216786853033521179,169926008843412544404973736856260661293909058204030058567434820854383346321915380650939076973269302206003550833493848788392063004,169926008843412544404973736856260494391398399314001597497890632043937443607195194806704453902924347490375794295120628650260672543,169926008843412544404973736856260494358805823692649820116380645392645584475264312807705738805146000117309380311458370300669964320,169926008843412544404973736856260561169511775511124477550077189480172319196432075963426622256880558225703563136824530754393452577,1013490819000004036242023009968661048943418300721446396176023149229222435036404852493116772347266850350506377850914,8664785156664732855093921744424488690968189807626446751454659375426955427983755399750539250110243147879012810212093988,2532094848802872663810457838419983704297438814819552668953936023798038809566316815500531312987249000968777555653582499877,8137500747199441314799471637058321864781364537461475381800736974128139367675484600635613379484910033888923064486440998,8414828679470996094881999117950235947122760415921072244289867910411709761655551060056376990023657695534786048436580392,4605853698745472982064634995222115717405734458169439704646036207206386043929526339584653744975678172773330986,20742921001393132861935270612336486132757571384959510003536509881831429314677283079437252962009930730082639953967349531521068,45780657933573518350083946359427058467920927418733067990931057429216698662133405166140108525473072847050148210184922855485485,5578372307873270870118459880123389986708495897320896494702219279451992787632180696866961727813047399400950793822577733679,5497680695827042265235549220767762782855867507074045654052324040404088521010626893156243150009407169170861151957576429619,1013791469146576942736337049258184408916313440832746487811971662274999987982385539789637054939356950506505450401846,309093609473049474307002886679952387429154589043017866970443505682768411947028771942885697717850484749921011611316279,1027200766536986827354371530136328293801181948488910771662487606936454141234748441923638669341768154969712556617784,8469006437991056422850445582913123837829240718530997889301269813551821532630365681325529290915158767663272112544657465,680953650734942216801866243369627573118145234879897122259626857239278898328879883378231750747557164168916577504309308,70981927391724830472157986084209970571150213747084995520355828573114145281936132660245332995258115084673737141080870203453,309093609473006916969050029104001613338247760937730190616945983729973572099483792922723285807695512822843744165408831,11403541417535369738367343430258573067779177200436983922563797193194303460708274484322594676668034027783316117248432173190382884390809664,70981927391724573595827763811569734532887157122220198244857928964063053139490830640466024871532375621487977563174467645505,70981927391724977256063667548511386458479614850658666996539313576010130024926540940819800187218917835515079931838515490882,70981927391724977256069409448786713663687513080649206500515135343106064487621853423309402658285831565861136189124809699395,20742921001393132861935270612336486127783914024981664402436860919930548204546283060340801834028620326345292365475519574159429,37731153500122914669073489880859571941609139829492992855767313151471399898247814487653614173132036899055645864007,8415797557062667192630321893324510670241500419090751047124951054890711669136699547114360733063896178042721652432810056,309093609473006916969050029104001734903287302912484620260572761518550896535040494674852884425090033303691318068883529,2592645885282658610130356413910699117949139412072468247661960485135838223863027907281900304781994424963048687036300111946,570245937188548575606680865869979723546094905157150756075783475204010824722964716825805848721976352386555522697730191530242126,8304010537043636616902476778670215403874800806437749995551577355094566856002451137769014637523813441289614877106745424,3022480755859425689088443370194483870313918865905493205873102186277498525538884719128569347479354035806137947931897337553110291296337,173312598803578182880647716307559395712147700407325273439716019958775743885854419296330093681356490121375713706301729340848713811,271466437187633445974784643454813469762906652230659188922623256402802101640573487524611546156168110331843371326435402476628848724,309093609473006916969050029104001613345662073483206597474445853856782727285301927589352975548503575316288283724591190,68034283009175400756156120035440828388705904643333128361999426966928564112079770088338691891676450744666666297017497661527,546034762315597302470198771146457389845391528956146036530851034898767006354245113463966219189207840147540892266103645292048473,8304952660038204760337287820707069109496142391049449410253135511287540778815779967499290649470389698260752508479713373,2967419107278430314271948121839390065537119,24578718847218967286803963734365694806664240667462436060273283659120374699500073303802146841172428950007743141210994730823003604542140513,21038363585986534304897073193021338010079635069907081103474940050136836100102753197712320057179527733442088395127945731627188539537143484985225334,20742921001393132861935270612336494283387667909072811759184937640333080632993499449765607488031395220360603828548557256896632,2592645888589828595061729079051958804535604139932522390860276849354081871840228947475447624468817985802041532399822680186,205818969248875668083922888258691319656149966092999307459783012344374944350221324603212032160709496978440109536701325565910283204518272413820,309095563882535847640846821630193865997608013832772720469730329928084720784709301310936277313207123307506296726597757,20742921001393132861935270612336486130270590945078971923068925929688325083862168806319981301276944478405925411447602698891390,8664553383749368037824089503642012446362882240968848715765211234306603691743682056729238038357881523804645530324283519,20742921001393132861935270612336486130270590945078971923082409196642436502631972590203056543737255967924767703751968340160640,8415784179764115712876255834843031358177792487202952465334967506161337821674092494304666763834401378400189182531187034,2532094848802872663810457838419981217074046746225460439829395251833728076630754009915697454061478175458765204869345292636,32453915507235824789238311336456546,36643772603675028621192876432590350732868418693783067823357440808015395906542851092116514143546483078992884465806071122820170711675311,546034762322985780280979193227721558601319717993319982298980642633138389076318074374772326316711634663934264953472565708435892,20839520978797638143008982928171537701603374511035634025335143457409994352189448596953308419202182081770655719228283322201077882162849808214241781,2568448172403542219326304086557415352084270565732149886199205004290533167871156108251350876987154523209448917282374415560331089769972405219839]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 118017503889286897630848195906684913717852213645038911850859335905699540243300426665316843060454970563857760127959788791731454541468080715177986560795674868316541554927442219026828125482329947695595268867292984770426649514354055465834614217795364337354187828711987056171848688732419713500546162789671449947459827304652202678144543040001708523117016626288499768710267960481047852857939368348990542335869616469021480641253340987457949129906271750084028553923272772553681864627781157290745080735687663636714488895845038566111796058181080785239256411003222075200802610126034832497788135918391795938844127504664069269029602398422322761506536345934528643958382438293246213136873561210231329309669975189684158996073287704690035526012287819752475709961139219921565415266756329706840242247538826287761828128132257895468377059876927257383813881424182085190725941623853975351934258417286297373644498930363898716485163214655533603696391194213573043107498518513703544731847446773047194859993423741445561059994539357336153908609453104079979318848188282970270465042698440344085586151675561063620612539682953492111456889235599480048922345585595426310269156198535454158718541379883331943813193638665482953922593015507611863481966700537138984790106007603654056061227708065830842749317666007067104606755456565115165827733729761311679378336069582102766408617222749959392158688560694601874585974551907294667128477297068905519740072276027640844740953716975630114567406132806715611895866317284871495368651286271913882723865601124381776874666159085567500991918444081991271493319224757193356322662029042628917073688243518832630011836237804114376554340506749067706558217478012700743951938639636843259055652986411282098828572865918259673679354672174000752528936776417174939500989462919919356672709749770076584083963271611562174827221514263236475252254686898889317612509942737068889649594908616702860583552653132142102747219870287384675285666830787422044080169451837901968611552784902248037179191215087070435674456482752117962359989119453931255908782048812817168069589827857508387057043626450353206779636793727852093033915589304764952728113127661383136218049765260539368808463429507166835571630697917115108102513719558267368948679841525476670941211496569510737533943349962595559624844282874482742718359762074158171821856368253898621851359495575717589504497102235108549555049407474997219194312608209738094530027079351897792438469136204845330619619174513697512908698442641466899860705336274446678935508229790919784569237879305612328678959779424178819227879955156334517468176960042689280769274210158259294433254695201710553375468326312883347866574298140342615715453400153989598867698810501383371053963226129487690722596244562579133972032210870238641051876036366877526837371682931432473556329452026893725596547525165684881557853468592466833545283514054561027156100727557258496939893277720877505374024335556542542084800963660595310699273778872484737332395324702449294806677024393298853446112476914484429116393686043814848032416089097138355740955375087930342326752067160964918082617163252583283240673926351009984594677997372999957813001238252525)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [271182714410914497495021633079165596162,21238955118096563157108357140209926523626181190347270117938055409607548230779605173656970606156126042582384839119423607517918,121244073073699475530539316746138589237941903820983988115481341478983718664909438668873079009957807173992035043,2532094848802872663810457838419982212327596180306739716697380082950374081582533212733766718328928998913970986114701439716,122858696099356485874713334656431258444262685573358458026592604021912112369675731973754372071347335657326490341,5588459220406923626719231733328498348134797311330477319830955229853047982562113203992457553202579224846606084111945806567,123702703590040832190986116745902426438475821489372385480128036714806499988076294383124138898891861909978591995,297767842154853556899502839632119215036,126216378073165950567711576447153513725588856717500821591744434082774567460269273732768879233100559662442460093,125409066560337445395624567492007179122428465841313586636188802811310370607886127080328232702405795420775232446,20742921001394936689463068565999421635452639882177430904390048100596071862533414065019565349558303830355165216259925367436258,37731153500122914669077564948794454245755187157110281474520149780992659414001413458024306817469989618028149584876,768647015177427244703553750939939866979449435259129948231658912348313048106822014619760201510491307296925760691475874646940577176270558307080201435766028029015471103]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 13088574678217094988216484471351053089745249686370436887600008703749647971028983871196004779346190901639467660532161803396297408298480122192469037949931811177110938200639188191183565213926089332533577925703216322226908943242799317784530339237447989516626818271287833210019353136693940200740554550639797544472527399128642779247434088684938047498392429716445327663235921198235378579033846067269858012636969461800924491256264588192279134264870928714228415171540736897453727926259862581435747328365268127416524002024318201438938170065895331698634376355267528465827332228583342438910727928899210433608474382516089695095375788780312752259335686549850435874178112923366570077413981642329626065506956893348780253771742167879612619503791312205621846401837647931929236651774465880131821209145064111351299597045477184674295775448338042363068942486978851864834915863809239423634043649301841303938798289758105356776376254521998818618356359989692392960619905399739558351066009269179582595676841109968994616025873589811850586700159367226949448298637580171699260018552088117929900754474951847373624721574758414638781720467760910589603759103647547802794398570681112509674834919534960907503003783427457660442393713708691869093624346632258116959311361420529705814138256815986293244424180353572399477953046169942628435173015653704544636542927327483592819915856882352674128029250988896096029806206815433036289971439311190662430846037180726673310352613984015838705325288519064467665158949041207976489803240559273091764344845111375065488298557689534515329893841327598066389756084248657955793644548568311467812015225648756126720465529384001751488700150539003801056748589534433718450698979187517365799903051157846690185424985002386328199393527154745630177849387584895535882016945108567213654204718441625997339505460980448044269381545796377376021087394535316887827965889065748221889404117609284608381897628467724608077111841785440411416995039702345257744319125260158065523035737928215269632226755938230609887195726588115538629331173787370597480644258912280822998170944654822852029418063944396147139717599974133349428912148379356817073425396104285695939882561443911320847390428029181638099170597956829826236941512609566171757360812746681474155482677136744795377291649046746263256439836390401187718311500940977604582771945339753563586322299715956313939072551189423589620409047210672759356674575615733490101541331592302502018989708253425208603124111719595191429671248913509771449602082042846681781164393861799598504000780749702289294013660913431052869997823478868183001952174404523774237357143360921336272665640910866290779515885732569964887016114569130179676483073649284648546875122759302214689162043319314466221727364526181371715512962067843875399958711842268855288010245404830276497775153985004229894968894101288715814230616074065659162482372312084500429896454467900292709725232650219294694)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [562238000335140744880936889065199672292233591974790217445073633427743367777775059618218344122879968392351]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 160 s18 13312 (Replay.Compact.unpack 160 13312 214595202963786070974628279752318289582715652599803348419839002201191145151770276687319665512499519003433412457336142397028182248735362566656258621100694160648619502823299710715433238720527386030126900591270952777855984668984220480647222493248506980629488137694468240082389716207369077196971446479877399982771658310287036057353917177504142144700041841934864462398568004201799980846152668244996377524898832658069579852694640228117017644222961886984491802707820113464557555996183768692400958651884613056981162830930773345040021964998040208495983534727377453945976949456624787600596072993659843481030605248852395000301054174060634037208476737179609134682446480393257345824293127986540815854267841789747090543758327137430589438719979913575047879022914246995908757155570419111598401850224992679907273008307946852140066313536738710906561932199567775326319718585011550830811935779351919481974760312396565025239792484222940969190305801695659989)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496746462261190879763652570890329904429904889104040552 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13471
  rw [show get s19 13471 = 3618503004345730155203496746462261190879763652570890329904429904889104040552 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496746462261190879763652570890329904429904889104040552)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b16 : f 16 = false)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496746462261190879763652570890329904429904889104040552 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496746462261190879763652570890329904429904889104040552 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=32 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=96 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b16,b20,b22,b23,b26,b29,b32,b48,b49,b51,b61,b65,b76,b77,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
    exact eq.mpr (j8.mpr trivial)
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b16 : plus l z d 16 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
    exact eq.mpr (j9.mpr trivial)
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
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b16 b20 b22 b23 b26 b29 b32 b48 b49 b51 b61 b65 b76 b77 b86 b90 b102 b113 b125
