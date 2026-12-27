import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 101716973625397) (leaf 39729766433))) (.fork (.fork (leaf 4243765) (leaf 138003676356763)) (.fork (leaf 83022725570691) (leaf 747768376060085868192602603558))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 56628540203047) (leaf 57842559)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 141304224768221) (leaf 123709890961621))) (.fork (.fork (leaf 70927023824959) (leaf 4506053)) (.fork (leaf 62129454243881) (leaf 118209782161559))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42548682827) (.fork (leaf 130306960629837) (leaf 470490374939))) (.fork (leaf 4325721) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))) (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 125908377247941))))) :=
  ⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 41206341687) (leaf 4292977)) (.fork (leaf 112706183602189) (leaf 105014166282395)))) (.fork (.fork (leaf 57236277) (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001))) (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 689))) (.fork (leaf 123709890961569) (.fork (leaf 475457037097) (leaf 4588029)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 4407735) (leaf 43219853397)) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))))) :=
  ⟨⟨⟨(monoC true 20 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 138005018599635) (leaf 106113677893777))) (.fork (.fork (leaf 472101184289) (leaf 38118957065)) (.fork (leaf 4538825) (leaf 120409073868827)))) (.fork (.fork (leaf 56728311) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 123709085524113) (leaf 1247920940039696207939779362936))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 8 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 130307766132963))) (.fork (leaf 452503003883) (.fork (leaf 99516876496949) (leaf 601)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))) (.fork (.fork (leaf 4489629) (leaf 467537224469)) (.fork (leaf 85218258280467) (leaf 673))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 4424189) (leaf 4538837))) (.fork (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542)) (.fork (leaf 123710025097375) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 4506097) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 102815008776219) (leaf 28039358603267))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447))) (.fork (leaf 4260137) (.fork (leaf 132505178579145) (leaf 58384681)))) (.fork (.fork (leaf 97318390046765) (.fork (leaf 4374829) (leaf 51809779796))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42145980485) (leaf 110511187370119))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912723574861) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 141304224686273)) (.fork (leaf 62125695672337) (leaf 4456857)))) (.fork (.fork (leaf 56367819) (.fork (leaf 106115691307167) (leaf 124801751244899))) (.fork (.fork (leaf 62127843418129) (leaf 476933612333)) (.fork (leaf 106115288719541) (leaf 43756789853))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407775) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (leaf 139104664330421) (.fork (leaf 123708011454609) (leaf 4538779)))) (.fork (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4374827)) (.fork (leaf 58384741) (leaf 139105067229307))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 47832447049751) (leaf 4571585))) (.fork (.fork (leaf 4391269) (leaf 49796268086)) (.fork (leaf 55531042021381) (leaf 4506083)))) (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 40132468775) (leaf 138003407790235)) (.fork (leaf 112706183635021) (leaf 1020129090227928585098253926428))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57056031) (.fork (leaf 15940131898786537499) (leaf 44964896879))) (.fork (leaf 4440533) (.fork (leaf 66527500754985) (leaf 118208171532423)))) (.fork (.fork (leaf 55614063) (.fork (leaf 1084509830362486425114991837238) (leaf 42682916941))) (.fork (.fork (leaf 140202833862871) (leaf 53565813)) (.fork (leaf 88521357598865) (leaf 57465681))))) :=
  ⟨⟨⟨(monoC true 24 6 (by decide)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 4325683))) (.fork (.fork (leaf 123709622493337) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 120407060602907) (leaf 56548065))) (.fork (.fork (leaf 4489697) (leaf 54663675)) (.fork (leaf 732911281978543932467369525284) (leaf 4276601))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72022507954179) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909))) (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 623) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 62125695672361) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 58203051) (leaf 457201197817))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 647) (.fork (leaf 55528894341157) (leaf 4587981))) (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 4530727)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)) (.fork (leaf 4292907) (leaf 137997233119323))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243795) (.fork (leaf 1247920940039705221736103870584) (leaf 58384725))) (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 70926889607261)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4972718) (leaf 65424633258023)) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016208))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571549) (.fork (leaf 57105189) (leaf 141304358969569))) (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 56187573) (leaf 138001260109979)))) (.fork (.fork (leaf 45636067449) (.fork (leaf 69823216672815) (leaf 443643552467))) (.fork (.fork (leaf 136905775308983) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4489725))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 66527500738601) (leaf 53823291506))) (.fork (leaf 641) (.fork (leaf 123709890896077) (leaf 69827109511271)))) (.fork (.fork (leaf 4588017) (.fork (leaf 88521223381137) (leaf 57613155))) (.fork (.fork (leaf 22541129293829) (leaf 132503030833297)) (.fork (leaf 136904298930329) (leaf 4456905))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 464449839883) (leaf 129207986053219))) (.fork (.fork (leaf 448207512287) (leaf 123709085556881)) (.fork (leaf 137997098901619) (leaf 4588027)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 631) (leaf 110511187435657))) (.fork (.fork (leaf 437334549187) (leaf 713101823203226734181224742928)) (.fork (leaf 121509793800269) (leaf 68727597867061))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4407711) (leaf 4506031))) (.fork (leaf 141303956250817) (.fork (leaf 123709622509721) (leaf 76425118900227)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 105015642808479) (leaf 124801482776611)) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 100617059360903) (leaf 58399683))) (.fork (.fork (leaf 11545476112387) (leaf 140204578824383)) (.fork (leaf 655) (leaf 112711552868493)))) (.fork (.fork (leaf 53959077) (.fork (leaf 56628540153895) (leaf 473577759523))) (.fork (.fork (leaf 99517816021045) (leaf 83022322917507)) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 58384761)) (.fork (leaf 140204713140347) (leaf 4243835)))) (.fork (.fork (leaf 4555201) (.fork (leaf 55530505150469) (leaf 4506001))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 4276533) (leaf 138003407855771))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (.fork (leaf 665) (leaf 141302345244833)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 52883652708) (.fork (leaf 100615985488007) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 123710025162959)) (.fork (leaf 121509793341517) (leaf 68727329169461))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (leaf 123709622493385) (.fork (leaf 69826572574767) (leaf 132507057627309)))) (.fork (.fork (leaf 56531679) (.fork (leaf 1104319288879598739917588643902) (leaf 4424161))) (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 615) (.fork (leaf 139103053652125) (leaf 114912724033613))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 141304358772929)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 96217938911367)) (.fork (leaf 54303183) (leaf 58186665))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(monoC true 30 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 4456887))) (.fork (leaf 645) (.fork (leaf 29140078370853) (leaf 4506061)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 4587977))))) :=
  ⟨⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 54876693) (leaf 4210987)) (.fork (leaf 137997233119347) (leaf 48934106603603)))) (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 140204578857083) (leaf 4440531))) (.fork (.fork (leaf 70926889607285) (leaf 124808194449539)) (.fork (leaf 134705812644067) (leaf 55253571))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40669405231) (.fork (leaf 139103322218701) (leaf 911196408632676376074215096368))) (.fork (leaf 57088803) (.fork (leaf 123710025179351) (leaf 67627146567723)))) (.fork (.fork (leaf 1208304440598833875861399470184) (.fork (leaf 56171187) (leaf 138001394393243))) (.fork (.fork (leaf 45501833335) (leaf 87420906365063)) (.fork (leaf 443509318355) (leaf 58006419))))) :=
  ⟨⟨⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 24 8 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 62129454227497))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 140202833862815)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 136904298930377) (leaf 4325661))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 45631544647683) (leaf 4407743))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 448073278175))) (.fork (.fork (leaf 4276521) (leaf 114912724066449)) (.fork (leaf 130304007577645) (leaf 4522491)))) (.fork (.fork (leaf 51944013910) (.fork (leaf 87421443301511) (leaf 629))) (.fork (.fork (leaf 4210999) (leaf 67627683438675)) (.fork (leaf 141304224555201) (leaf 16228362279233740827))))) :=
  ⟨⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 58383297) (.fork (leaf 140204578889919) (leaf 85214231765019))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 653) (leaf 4456927))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 31 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (leaf 134705544077493) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 137996964552795))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 58384743) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242)))) (.fork (.fork (leaf 4596271) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 599) (leaf 123709890928845)) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 85218258313243) (leaf 15935627749403353115))) (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 671)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 57731273269289))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 123710025162911) (leaf 53582199))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩,⟨(monoC true 19 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 106113677910169))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)))) (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 463241732871))) (.fork (.fork (leaf 125909315919971) (leaf 4522465)) (.fork (leaf 54680061) (leaf 4301323))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318390243373) (.fork (leaf 4407803) (leaf 4268551))) (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 110510650499207)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 121510062301261) (leaf 4391281))) (.fork (.fork (leaf 122606218076311) (leaf 57269049)) (.fork (leaf 141304224751809) (leaf 4243739))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709622067353) (.fork (leaf 56351433) (leaf 106115691372703))) (.fork (.fork (leaf 5218911) (leaf 54335955)) (.fork (leaf 476799378221) (leaf 70927023808625)))) (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 38655893521))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99513654550581) (.fork (leaf 132507191861423) (leaf 4489627))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)) (.fork (leaf 54431396159491) (leaf 55024167)))) (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4571563) (leaf 140204578398331))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)) (.fork (leaf 61029808365607) (leaf 117110136316053))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452771472107) (.fork (leaf 4424117) (leaf 139103053717709))) (.fork (.fork (leaf 53002939) (leaf 467805692693)) (.fork (leaf 141304358969537) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 460288582399) (leaf 138001260044443)) (.fork (leaf 681) (leaf 96217938927759))))) :=
  ⟨⟨⟨(incC true 14 28 7 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475322802985) (.fork (leaf 4522493) (leaf 4235779))) (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 138005152948451) (leaf 106113677893785))) (.fork (.fork (leaf 68725987057741) (leaf 99513654485043)) (.fork (leaf 136903761928345) (leaf 4473289))))) :=
  ⟨⟨⟨(incC true 29 59 10 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 132505178579089) (leaf 137997098901611)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 66528037642343) (leaf 100615582834823))) (.fork (.fork (leaf 105015642742935) (leaf 42414448713)) (.fork (leaf 66528306044981) (leaf 141303956119745))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 62129856897103) (leaf 16512158879041675419))) (.fork (leaf 138004481728683) (.fork (leaf 4571545) (leaf 56498907)))) (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 54483429) (leaf 114912858316945)) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 135804653068439) (leaf 70926889590897))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 44025258081) (leaf 112711552966797)))) (.fork (.fork (leaf 442032743119) (.fork (leaf 57826173) (leaf 134702322573365))) (.fork (.fork (leaf 4456897) (leaf 4243813)) (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 7 14 4 (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 64328208916533)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (.fork (leaf 4276531) (leaf 62129856700463)) (.fork (leaf 139104127590573) (leaf 102814874558491))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 463107498759) (.fork (leaf 4456929) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 1119166712108022117865006071876) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 84122371432583) (leaf 53188935))))) :=
  ⟨⟨⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 141304224751857))) (.fork (.fork (leaf 26941055115281) (leaf 120406925860891)) (.fork (leaf 16512123694669062235) (leaf 4456937)))) (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 54628696190))) (.fork (.fork (leaf 55810695) (leaf 4473271)) (.fork (leaf 43354087511) (leaf 440556167885)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 139104933028021) (leaf 123708011454621))) (.fork (.fork (leaf 472235418401) (leaf 1134023806189564056888371396682)) (.fork (leaf 4407707) (leaf 54893079))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506252353681) (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432))) (.fork (leaf 4506027) (.fork (leaf 4243797) (leaf 140204578791547)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 65428391780451) (leaf 128108474425541))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 4972590) (leaf 123709890863261))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4538781) (leaf 467671458581))) (.fork (.fork (leaf 131404458745903) (leaf 141304358969585)) (.fork (leaf 26941189365801) (leaf 62129722662957)))) (.fork (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679))) (.fork (.fork (leaf 34638307647519) (leaf 96216999387271)) (.fork (leaf 4571565) (leaf 4465183))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)))) (.fork (.fork (leaf 4555249) (.fork (leaf 123708011454623) (leaf 132504104607917))) (.fork (.fork (leaf 123709622395033) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 4456895))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309289) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407)) (.fork (leaf 42280214599) (leaf 713101823203226734181090525200)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849))) (.fork (.fork (leaf 4374811) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 4456951) (leaf 478275953455)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 95118293082253)) (.fork (leaf 441898509007) (leaf 57809787))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 3 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (.fork (leaf 78624276406403) (leaf 4506059))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 58384753))) (.fork (.fork (leaf 4407723) (leaf 841863304062557166928214507588)) (.fork (leaf 139105067032699) (leaf 124807791796355))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 65427989127267) (.fork (leaf 50064736314) (leaf 55237185))) (.fork (.fork (leaf 40266702889) (leaf 139103322218709)) (.fork (leaf 109411541508227) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 4440477) (.fork (leaf 57072417) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 123710025179345) (leaf 443375084243))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 24 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843434573) (.fork (leaf 140204444672215) (leaf 57990033))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050)))) (.fork (.fork (leaf 55630449) (.fork (leaf 1084509830141125496230477217846) (leaf 140202833862863))) (.fork (.fork (leaf 4292897) (leaf 4489713)) (.fork (leaf 123705863954585) (leaf 67626072694811))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 127008827564131) (leaf 4538849))) (.fork (leaf 447939044063) (.fork (leaf 4227369) (leaf 123709085556937)))) (.fork (.fork (leaf 4325753) (.fork (leaf 42334217674757) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 67627817787491) (leaf 105014032031887)) (.fork (leaf 141304224686305) (leaf 4424089))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 11 22 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461630923525) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (.fork (leaf 457335431929) (leaf 4571575)) (.fork (leaf 649) (leaf 85221748859011)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 139104664461493) (leaf 123708011454617))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785))))) :=
  ⟨⟨⟨(incC true 20 41 7 (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 134705544192197) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (.fork (leaf 4473303) (leaf 86322064891931)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)))) (.fork (.fork (leaf 46173003905) (.fork (leaf 69823216607263) (leaf 141302345474265))) (.fork (.fork (leaf 123710025113807) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 54429248413699))) (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 123705863938201)))) (.fork (.fork (leaf 57629541) (.fork (leaf 4465183) (leaf 4506057))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 8 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)) (.fork (leaf 135805726941411) (leaf 118207768879239)))) (.fork (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 4571567) (leaf 141303419248833))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (leaf 1105924) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 70926889590881) (leaf 85218258296859))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 657) (leaf 33538661785629))) (.fork (.fork (leaf 4587999) (leaf 473711993635)) (.fork (leaf 138003542139035) (leaf 109410601984131)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 4456849) (leaf 95115071037483)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 101716973625397) (leaf 39729766433))) (.fork (.fork (leaf 4243765) (leaf 138003676356763)) (.fork (leaf 83022725570691) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 56628540203047) (leaf 57842559)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 141304224768221) (leaf 123709890961621))) (.fork (.fork (leaf 70927023824959) (leaf 4506053)) (.fork (leaf 62129454243881) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 42548682827) (.fork (leaf 130306960629837) (leaf 470490374939))) (.fork (leaf 4325721) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))) (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 41206341687) (leaf 4292977)) (.fork (leaf 112706183602189) (leaf 105014166282395)))) (.fork (.fork (leaf 57236277) (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001))) (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 689))) (.fork (leaf 123709890961569) (.fork (leaf 475457037097) (leaf 4588029)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 4407735) (leaf 43219853397)) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 138005018599635) (leaf 106113677893777))) (.fork (.fork (leaf 472101184289) (leaf 38118957065)) (.fork (leaf 4538825) (leaf 120409073868827)))) (.fork (.fork (leaf 56728311) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 123709085524113) (leaf 1247920940039696207939779362936)))))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 130307766132963))) (.fork (leaf 452503003883) (.fork (leaf 99516876496949) (leaf 601)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))) (.fork (.fork (leaf 4489629) (leaf 467537224469)) (.fork (leaf 85218258280467) (leaf 673))))) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 4424189) (leaf 4538837))) (.fork (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542)) (.fork (leaf 123710025097375) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 4506097) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 102815008776219) (leaf 28039358603267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447))) (.fork (leaf 4260137) (.fork (leaf 132505178579145) (leaf 58384681)))) (.fork (.fork (leaf 97318390046765) (.fork (leaf 4374829) (leaf 51809779796))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42145980485) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 114912723574861) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 141304224686273)) (.fork (leaf 62125695672337) (leaf 4456857)))) (.fork (.fork (leaf 56367819) (.fork (leaf 106115691307167) (leaf 124801751244899))) (.fork (.fork (leaf 62127843418129) (leaf 476933612333)) (.fork (leaf 106115288719541) (leaf 43756789853)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (leaf 139104664330421) (.fork (leaf 123708011454609) (leaf 4538779)))) (.fork (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4374827)) (.fork (leaf 58384741) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 47832447049751) (leaf 4571585))) (.fork (.fork (leaf 4391269) (leaf 49796268086)) (.fork (leaf 55531042021381) (leaf 4506083)))) (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 40132468775) (leaf 138003407790235)) (.fork (leaf 112706183635021) (leaf 1020129090227928585098253926428))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57056031) (.fork (leaf 15940131898786537499) (leaf 44964896879))) (.fork (leaf 4440533) (.fork (leaf 66527500754985) (leaf 118208171532423)))) (.fork (.fork (leaf 55614063) (.fork (leaf 1084509830362486425114991837238) (leaf 42682916941))) (.fork (.fork (leaf 140202833862871) (leaf 53565813)) (.fork (leaf 88521357598865) (leaf 57465681))))) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 4325683))) (.fork (.fork (leaf 123709622493337) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 120407060602907) (leaf 56548065))) (.fork (.fork (leaf 4489697) (leaf 54663675)) (.fork (leaf 732911281978543932467369525284) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 72022507954179) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909))) (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 623) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 62125695672361) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 58203051) (leaf 457201197817))))) (.fork (.fork (.fork (leaf 647) (.fork (leaf 55528894341157) (leaf 4587981))) (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 4530727)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (.fork (leaf 48051224604) (leaf 990414902064898750246514917392)) (.fork (leaf 4292907) (leaf 137997233119323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243795) (.fork (leaf 1247920940039705221736103870584) (leaf 58384725))) (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 70926889607261)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4972718) (leaf 65424633258023)) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4571549) (.fork (leaf 57105189) (leaf 141304358969569))) (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 56187573) (leaf 138001260109979)))) (.fork (.fork (leaf 45636067449) (.fork (leaf 69823216672815) (leaf 443643552467))) (.fork (.fork (leaf 136905775308983) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 66527500738601) (leaf 53823291506))) (.fork (leaf 641) (.fork (leaf 123709890896077) (leaf 69827109511271)))) (.fork (.fork (leaf 4588017) (.fork (leaf 88521223381137) (leaf 57613155))) (.fork (.fork (leaf 22541129293829) (leaf 132503030833297)) (.fork (leaf 136904298930329) (leaf 4456905))))) (.fork (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 464449839883) (leaf 129207986053219))) (.fork (.fork (leaf 448207512287) (leaf 123709085556881)) (.fork (leaf 137997098901619) (leaf 4588027)))) (.fork (.fork (leaf 52212482138) (.fork (leaf 631) (leaf 110511187435657))) (.fork (.fork (leaf 437334549187) (leaf 713101823203226734181224742928)) (.fork (leaf 121509793800269) (leaf 68727597867061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4407711) (leaf 4506031))) (.fork (leaf 141303956250817) (.fork (leaf 123709622509721) (leaf 76425118900227)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 105015642808479) (leaf 124801482776611)) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 100617059360903) (leaf 58399683))) (.fork (.fork (leaf 11545476112387) (leaf 140204578824383)) (.fork (leaf 655) (leaf 112711552868493)))) (.fork (.fork (leaf 53959077) (.fork (leaf 56628540153895) (leaf 473577759523))) (.fork (.fork (leaf 99517816021045) (leaf 83022322917507)) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 58384761)) (.fork (leaf 140204713140347) (leaf 4243835)))) (.fork (.fork (leaf 4555201) (.fork (leaf 55530505150469) (leaf 4506001))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 4276533) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (.fork (leaf 665) (leaf 141302345244833)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 52883652708) (.fork (leaf 100615985488007) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 123710025162959)) (.fork (leaf 121509793341517) (leaf 68727329169461)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (leaf 123709622493385) (.fork (leaf 69826572574767) (leaf 132507057627309)))) (.fork (.fork (leaf 56531679) (.fork (leaf 1104319288879598739917588643902) (leaf 4424161))) (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))))) (.fork (.fork (.fork (leaf 615) (.fork (leaf 139103053652125) (leaf 114912724033613))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 141304358772929)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 96217938911367)) (.fork (leaf 54303183) (leaf 58186665)))))) (.fork (.fork (.fork (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 4456887))) (.fork (leaf 645) (.fork (leaf 29140078370853) (leaf 4506061)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 4587977))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 54876693) (leaf 4210987)) (.fork (leaf 137997233119347) (leaf 48934106603603)))) (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 140204578857083) (leaf 4440531))) (.fork (.fork (leaf 70926889607285) (leaf 124808194449539)) (.fork (leaf 134705812644067) (leaf 55253571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40669405231) (.fork (leaf 139103322218701) (leaf 911196408632676376074215096368))) (.fork (leaf 57088803) (.fork (leaf 123710025179351) (leaf 67627146567723)))) (.fork (.fork (leaf 1208304440598833875861399470184) (.fork (leaf 56171187) (leaf 138001394393243))) (.fork (.fork (leaf 45501833335) (leaf 87420906365063)) (.fork (leaf 443509318355) (leaf 58006419))))) (.fork (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 62129454227497))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 140202833862815)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 136904298930377) (leaf 4325661))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 45631544647683) (leaf 4407743)))))) (.fork (.fork (.fork (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 448073278175))) (.fork (.fork (leaf 4276521) (leaf 114912724066449)) (.fork (leaf 130304007577645) (leaf 4522491)))) (.fork (.fork (leaf 51944013910) (.fork (leaf 87421443301511) (leaf 629))) (.fork (.fork (leaf 4210999) (leaf 67627683438675)) (.fork (leaf 141304224555201) (leaf 16228362279233740827))))) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 58383297) (.fork (leaf 140204578889919) (leaf 85214231765019))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 653) (leaf 4456927)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (leaf 134705544077493) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 137996964552795))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 58384743) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242)))) (.fork (.fork (leaf 4596271) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 599) (leaf 123709890928845)) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 85218258313243) (leaf 15935627749403353115))) (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 671)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 57731273269289))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 123710025162911) (leaf 53582199))))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 106113677910169))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)))) (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 463241732871))) (.fork (.fork (leaf 125909315919971) (leaf 4522465)) (.fork (leaf 54680061) (leaf 4301323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390243373) (.fork (leaf 4407803) (leaf 4268551))) (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 110510650499207)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 121510062301261) (leaf 4391281))) (.fork (.fork (leaf 122606218076311) (leaf 57269049)) (.fork (leaf 141304224751809) (leaf 4243739))))) (.fork (.fork (.fork (leaf 123709622067353) (.fork (leaf 56351433) (leaf 106115691372703))) (.fork (.fork (leaf 5218911) (leaf 54335955)) (.fork (leaf 476799378221) (leaf 70927023808625)))) (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 38655893521)))))) (.fork (.fork (.fork (.fork (leaf 99513654550581) (.fork (leaf 132507191861423) (leaf 4489627))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)) (.fork (leaf 54431396159491) (leaf 55024167)))) (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4571563) (leaf 140204578398331))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)) (.fork (leaf 61029808365607) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 452771472107) (.fork (leaf 4424117) (leaf 139103053717709))) (.fork (.fork (leaf 53002939) (leaf 467805692693)) (.fork (leaf 141304358969537) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 460288582399) (leaf 138001260044443)) (.fork (leaf 681) (leaf 96217938927759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 475322802985) (.fork (leaf 4522493) (leaf 4235779))) (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 138005152948451) (leaf 106113677893785))) (.fork (.fork (leaf 68725987057741) (leaf 99513654485043)) (.fork (leaf 136903761928345) (leaf 4473289))))) (.fork (.fork (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 132505178579089) (leaf 137997098901611)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 66528037642343) (leaf 100615582834823))) (.fork (.fork (leaf 105015642742935) (leaf 42414448713)) (.fork (leaf 66528306044981) (leaf 141303956119745)))))) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 62129856897103) (leaf 16512158879041675419))) (.fork (leaf 138004481728683) (.fork (leaf 4571545) (leaf 56498907)))) (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 54483429) (leaf 114912858316945)) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 135804653068439) (leaf 70926889590897))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 44025258081) (leaf 112711552966797)))) (.fork (.fork (leaf 442032743119) (.fork (leaf 57826173) (leaf 134702322573365))) (.fork (.fork (leaf 4456897) (leaf 4243813)) (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 64328208916533)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (.fork (leaf 4276531) (leaf 62129856700463)) (.fork (leaf 139104127590573) (leaf 102814874558491))))) (.fork (.fork (.fork (leaf 463107498759) (.fork (leaf 4456929) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 1119166712108022117865006071876) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 84122371432583) (leaf 53188935)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 141304224751857))) (.fork (.fork (leaf 26941055115281) (leaf 120406925860891)) (.fork (leaf 16512123694669062235) (leaf 4456937)))) (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 54628696190))) (.fork (.fork (leaf 55810695) (leaf 4473271)) (.fork (leaf 43354087511) (leaf 440556167885)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 139104933028021) (leaf 123708011454621))) (.fork (.fork (leaf 472235418401) (leaf 1134023806189564056888371396682)) (.fork (leaf 4407707) (leaf 54893079))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506252353681) (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432))) (.fork (leaf 4506027) (.fork (leaf 4243797) (leaf 140204578791547)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 65428391780451) (leaf 128108474425541))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 4972590) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4538781) (leaf 467671458581))) (.fork (.fork (leaf 131404458745903) (leaf 141304358969585)) (.fork (leaf 26941189365801) (leaf 62129722662957)))) (.fork (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679))) (.fork (.fork (leaf 34638307647519) (leaf 96216999387271)) (.fork (leaf 4571565) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)))) (.fork (.fork (leaf 4555249) (.fork (leaf 123708011454623) (leaf 132504104607917))) (.fork (.fork (leaf 123709622395033) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4309289) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407)) (.fork (leaf 42280214599) (leaf 713101823203226734181090525200)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849))) (.fork (.fork (leaf 4374811) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 4456951) (leaf 478275953455)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 95118293082253)) (.fork (leaf 441898509007) (leaf 57809787))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (.fork (leaf 78624276406403) (leaf 4506059))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 58384753))) (.fork (.fork (leaf 4407723) (leaf 841863304062557166928214507588)) (.fork (leaf 139105067032699) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 65427989127267) (.fork (leaf 50064736314) (leaf 55237185))) (.fork (.fork (leaf 40266702889) (leaf 139103322218709)) (.fork (leaf 109411541508227) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 4440477) (.fork (leaf 57072417) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 123710025179345) (leaf 443375084243))))) (.fork (.fork (.fork (leaf 62127843434573) (.fork (leaf 140204444672215) (leaf 57990033))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050)))) (.fork (.fork (leaf 55630449) (.fork (leaf 1084509830141125496230477217846) (leaf 140202833862863))) (.fork (.fork (leaf 4292897) (leaf 4489713)) (.fork (leaf 123705863954585) (leaf 67626072694811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 127008827564131) (leaf 4538849))) (.fork (leaf 447939044063) (.fork (leaf 4227369) (leaf 123709085556937)))) (.fork (.fork (leaf 4325753) (.fork (leaf 42334217674757) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 67627817787491) (leaf 105014032031887)) (.fork (leaf 141304224686305) (leaf 4424089))))) (.fork (.fork (.fork (leaf 461630923525) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (.fork (leaf 457335431929) (leaf 4571575)) (.fork (leaf 649) (leaf 85221748859011)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 139104664461493) (leaf 123708011454617))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 134705544192197) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (.fork (leaf 4473303) (leaf 86322064891931)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)))) (.fork (.fork (leaf 46173003905) (.fork (leaf 69823216607263) (leaf 141302345474265))) (.fork (.fork (leaf 123710025113807) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 54429248413699))) (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 123705863938201)))) (.fork (.fork (leaf 57629541) (.fork (leaf 4465183) (leaf 4506057))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)) (.fork (leaf 135805726941411) (leaf 118207768879239)))) (.fork (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 4571567) (leaf 141303419248833)))))) (.fork (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (leaf 1105924) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 70926889590881) (leaf 85218258296859))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 657) (leaf 33538661785629))) (.fork (.fork (leaf 4587999) (leaf 473711993635)) (.fork (leaf 138003542139035) (leaf 109410601984131)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 4456849) (leaf 95115071037483)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281874,2432231888811823126,868114404279976009485094936,3961659608259595000986059673646,127596536630518583349,8451416384296620163979120697,8451416384296690532723298363,559878120757257931113495510918467675,147384471654,109803245671,8212023098997335974059544688,4476666848432088471460022194289,36775956594,38923702387,43219193972,44830003317,45366939766,49125494903,51273240696,52884050041,53420986490,53957922939,54494859388,56105668733,56642605182,57179541631,57716478080,58253414529,59327287426,59864223875,60401160324,62548906117,64159715462,64696651911,66844397705,68992143498,7933077041465602528099012748,7959673704645029549295374477,1901354979471,1907260625040,127989809984170758290,15624128417435805,15575371702440094,1038482444534174224814241,303476245283290184458277057,65443329058143235851358277046473,1761687081162,120540664012,1439801270833192475938840372119165069064391943890276564,146312696021,150605435095,123761889497,148996395226,93546141322454630607524528180994954336668687929566,133428187360,146312433889,129132171491,534159391467474213483543551868506343,118260847290719539433,103009051139467647226090,121467608145554378992,244597424051107799771622916636940865778,252573684006177816238196290913606439155,8153984033592630577723019510,4482700129461215894136961126892461297912,148461097217,146850484482,91719977986751634469926901208583196203020626432265,1840079802635,3644632100508856551023087980821,15324652449206556,1797660381471,1803565961504,15320253865824545,1031704150026294503215399,145237709099,1798198038829,311057201673539447808240220712296157492,150605697333,148997968182,126769088193474859320,1846523040058,1852427899196,121503641340619854141,1834710438206,15223485031092551,3070233959825051595825392324936,1786386157897,337644682622688423273093138116352282955,121467801659600867660,15421421283807566,148459786580,123125328636371276117,15131114779873622,8318411522332272346358092125,119089606531404501342,126764729727234609503,4721985020816235739213540194724495855973,147386503526,730416145139295392617681729139864373028979547398476135,70581075010332554258768285503851,1051739546661867618931055,567179788214572678761046820105851255,147386044792,3693336544184603002,2537312164294505940833084543154473998061948,133428318593,15025548778312066,122296565148254540169,127161046494980149643,1051739115552189626388876,8398524109233535368553402765,8345329897430965788102201742,126372767029025149327,8068479389593587609841537424,8148270264575584211489100177,27585295333006009325259093646643602,305740289611161949215212099532488085908,1051738754028333201691044,128386126751916298663,8451413137669663191098036650,45110495644783211040979675639321003,90989004122520579011121121537226811674958311461293,38944454999495923014058473184825777,1041729071504341245628852,121503834854666342838,39025891611976700758224191554064823,319034273459795795980923271567020921273,126764681347112178106,123918058929422537148,4971874301383395579727426818493,8451413137669733559842214334,150607008191,127161042247548441024,3367337155829698736964179202497,68800059097207241285037682954691,90989004122520579011160741663113041916900956967364,2439272292007333915841851488161085662433742,69235813985132034476676201386448,20402606548,8533844405090736984523903445,1870148243926,41945271053836209382297112546185688,69235813985132070505473220350426,271180767299596173564473761249782141404,70581075010332608579074835452384,225985960004830868458990729612585734625,15623750214062564,271179793743935201531046476141237637612,145237971438,69235813991036703948119510979059,170730656244,4736615763168766612058005986942802563574,4692738435204877347167925724912848835063,120540926456,536111811079940007013705143766061562,93181479624075225660766507774369183660844276257279]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 518802816646233529379635177540975062909141797427806761007400447608096455932740397771615057603822609135479374252136720772295465110939413059145903858795722360657893905805701957787144499920377588075088787593271840780434975843345701030521039958673740822750277064361335858495329672186412276582396890548701197539922932387721209843667630140169452303948527901903721290642016134587006859830183352945859477167781679511129510215412117354296174705824611379044185310330512515246338338242036543003228324766356852267765478528053349690762336194841770538550547780715905224049323790785022170508896681842977085716761570126247433155217518789799124649805738306444572659488071988801174558578256291398385017611525318513030012783358707550218559595604700458179719393760799817454376562274307304283206814607502774288494691234957761085113645994126474374283398068194449123823054234738636953835538322805695408178416234995962160511326435957770628339032778403887855827627706586986862308633398929071784885929112343195597693086583107888420750950458118018068295238488183036725508398389077600559199308273418969638586914211321017985658300723713785801966530003366206425421917267895831825508576056321926648844585457713580519771781269346993082278153535457754226571159621923837422530074831513736349505150853363475316373196364181243100152247499249077837353201974877870188821220869567536544826073188977558181672664163423294431083176475092051361166209168434228326839400872621539853348240153784854823298776546637377280859970532971804223218772470123285339520086181994974942207714966998399265096231793908408853165728709064166897281164913219844503531722439465386921095292658544695149816461141877150474792646923261439640540221862075708120732902789114912440999984401309847301316887894239411861666313097484935506746124991618967071380208252842736734731495933921010510619213207404726398081571143726295655228768811363333717290438328252453963205269285013656652710610130310362490632402115645401227956302527877701979811243667426101737280920222167829422754980688190667453173210379338958536888845858403144455322785892580716997173423579249454250134041082085698729084431373032750047177323320319320880277587967020138185988634002787289482240672939439579416583123872728941863471196681482054884142992730849433703587028614162484960860130414599906427668412346491161536695523476806926218056742507016033973271806584855488041570602466534491580246445253423375436774595753272520503634817935101865163946953128847079519164632620063123198561344583476149816434305308194262715687791568977037831605427836778696521191000704614498880920816189381669267055239609663070249983268579284342313766356282697228755785605171768163562133742118196366164155331773008607643930565119273463151734043459327246974652050569845903404890246904525355002931747858719527220107555989316690718624095195331885996911920185987128149910898265011740985277422809279443072763624901409017663355432763738482089557858469222178482979356020370128881193931377240202419631578376193694653657124698642134970628500927131240779559081175379697714150332117609307473315968414107448544029470191083394079519991511310405180716196728383814020851671351179448153323105351841066865259702344368164774029634295925185314845201511910380366696633674381948808191065408319016912380374493332128299658421742718521412967450192282416481027657053264262676049193498873937704927165540757980427505296034920529101441030238865267576112303586970410207071131757624689406443807209679430931122563066856031199351327470771880878522925638555326594326817412510657408718909356667148525505706)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [93181479624075225660707078188822138465730928054785,721432659414742996290029622703245380099675493947675142,135576195594,69235815202176403069772645077516,147387617819,297765327136073585753056527721607205406,297767761025218769955777777254577213988,46710264369,148457951798,1038482426519775446143553,297762730957926503398663511738679300674,196735561082546016637584678490133959239,36997412994932236559293698757726794,1798197318219,1845984662116,1038482372476579113144933,1845986103911,1857798705768,140938351209,42269611266746657269405941041074795,730416145139295398599856786899428540779917382645846641,271180036934751020713509114522490376821,244597423456874819511891398246761239158,1031694024579704590013049,133425566331,249909548939914125583305462955811443325,536106819702074830901592862167765638,2414409313834970652469633836065380655841355858285198,30506011840789485154589468643824273,64987088916301412103226778555029,8451637450077511537241461401,4991683760158820886944415486621,25151445798269497118827035401327263,2432231873779438240,2432231880221889185,128386078372599272103,8318655609919902329097786068,1377623211850386526378156541195948244701921,283144549279841255679351079270186554082,9833197860365142662722582444608522269206364668666198790891,124314375698778886894,147385455343,559878120757249813249022404493906679,4511417586620039443307191430479691748090,4338039321449963725856814863099,3961699507091521129016755229438,4337971620718603565688125330175,123918058931033346817,4912455596463784758257938600706,297767842154853557047076794422966358788,303467979844908465599124233,69235813991036703948121926898442,8451637449356935600889205515,36347989608005851935649620457165580,24015571421209230546577961925251854,29857420400348812579478538015904527,27585869709377320450984302746440466,3723878398533908730527935632147,40891873363221060489675868710015765,37970849813664483375029323816407830,24015403004543931401038843736167191,297767842154864438117323086832750039833,297767842154857184562459473043582358298,9902581780405981551575732933939101596444889891,3961659608259324778411347677988,236621000826574076888484617188686304038,3644650234838908665829292249895,3644650234838872628229737812776,3644650234838908665822849798953,3723869935610413541557664486186,4991683760158784831759117456171,4991683760158820886948710454060,3723878398533908756920509666094,4516285765982939033117443494703,4516266421989107470946063881008,4516285765982939033116906623793,4654922961124831598195174478642,4753961791930654664802058638131,4753999269073784576075503768372,4753999269073820604872522732341,4753999269073820613670763238198,4635142516864261006841076126519,4991675297235325671585865274168,273838817444890227954842297307277169465,3723878398533872701730916668218,4338039321449945700459967353659,4338039320564501984921908876092,4338039321449963725856814338877,3406927058127680724413459469118,2852329916837526660237551473471,2852329916837526664635597984576,3961620920271913868842934473537,3961659608259595000986596676418,3961659605898141536976525071171,4833217762395335503445597885252,4753999269073820613668615754565,4753999269073820613670764811078,4912455596463820795857493037895,4912455596463820795857494086472,4912455596463820795851050586953,3367337155829644687171580990282,27585315112239720600590357585597259,4753961791930654664802059719500,40242826342706877899512577476957005,11107018054345552226680508951688139331301643088,1810011362130,1810548298579,1834173502292,1869611307861,1881960846166,1894310384471,44785719597174923942692205560664920,44461201043516497215909049540088665,44947978874004137306083783570953050,43812421430149504133847051557016411,44786076203709068153779755927016284,45435113311025921607346067968168797,2874808458382213145445595217498013557986142,2853030386899273083783939242622380392452959,42513000181990477314493308056507232,4736722380576216223084564762222084166497,38803245693227757678421519636638503999542114,146312631139,44217812128272677170821682524656485,44217990394058842542234905365320551,44218069622222537542325996582736745,44218049870799285927118155486925675,528804429274477479485345816635347822,139865985903,139866051440,2836760639152245844196677129530331121488754,42269433000960491897992718200410996,42269690494910352269497032258491254,42269789607494636109080268566762360,138791064441,138791326586,145238233979,145238889340,145239282557,43893293574614250444038526504080255,43893650181148394655126076870431617,150606418818,150606680963,45515886342906384077954306606961541,45516064608692549449367529447625607,144159576968,43567507215594198805125342282716042,43567685481380364176538565123380108,148459918221,148458935182,148459656079,148459852688,148461032337,44867027501375695995801217406473107,44867086978116139380684467528078229,45029286778204909359192795416761239,45029366006368604359283886634177432,140940972953,42594209048568778996280188279067547,142012093340,126296249811261002654,126332283006326477727,69235813992955435547764557419426,37197079028237743841149935588224282214372260,558093268712135992523297119877665702,127989809983096886183,8615846824533484254498001832,123125280256248845226,36843219267795729181776880734129774940722094,554523564621892117937061686239761328,554523564621893003380777224298435506,37676208563914387261949223494010927549879220,124710789224084607925,125539504332078912439,125503519518209741752,125539552713275216825,4586521565253371375722615702271308927932,127125013299914675134,127989761602974454719,8533633080181671171888518081,121467801658526995395,119053577583770801093,119089610778836276167,4391782442639717943107841208902993679304,7991968198422224904444122058,66314182399080092821248616272844,120674974607915553742,120711007802981028816,543652193074331871110774166021542866,36472992052585609469737219363277668569781206,3049092192575986951805936803254530428998616,2967424424514961720574726897470906058249179,3010980567480841843898038847222172389315550,4476666850645913939685159310304,27422946905149826026989548906583011,304413576891686011279253352534727824358,40080557174451183692190109838808040,297767842154864438560189090580207244265,36186334530542978556260243550868459,297767842154864438117377160818630595564,297767842154864438560189097180766671853,37808897577396936539983683141571567,38782482959815115313539482408293361,40729594281769217737377141439009778,297767761342142300788023589052633584627,4912454387537766925862673224693,271180036934749811787599425701745005560,2983742022928502843902371371431153978151930,3016409130152912936394855333744603726451708,3005544026357473576047363135114132470993918,372204610513096235968592121683641242623]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3639561075380079642989370211551546839039026465971151378014117726394234164308459167191749027616796290554197828893667156244857471529635407880992511632630716059117015104056560731641191954935932312997275532015780844242579904013952792376372396376632780849660207035729953915437257851649313501332790642796950679273161900354194773553375423252440087692384304515444623463243787055180002388948636700354622826478205600189812486055060135752361576561476579396790916156803427250894837148208522070392921821168403740194047255644219964803285951566091143929544482196257225847596577968190695420269489747864545455180417819422683460075540943158325987266471261435224268613248098087202785951469539170428603997910262130536273162061225545466110352321081680345924687471770557977804748800390762061163516270841168071149320876947850359705265298824628494547174951919034437478202707979444608404020121194358949793894540799108619814505504211193683131792391439372083528521661719213861889992851731509229347742003669007373848824504148161950170169572561844252413971587599345382183399816429022097372773565226076200623166843689513379112517206082133059846306742896422139988436308910070326092484623716665364179294392639397945702434012633227303788295089321307094077668426542084999911154903249401988230206876628167594897817531920897537231763752396509216800240459536374495330938656106651827818025881292930543806713811172910353810927052573706076188427322448422512978898691739045164503715729453643212208841744408774797656868143997078667719529643036617561764819146888438621806832200769275857140918738964749572293915477808741904803319534890384730347506148924471550356266555523838943387963507781403489528458675469198091736411788932619654100552297944203213337524622007335590832977972718289830332817516219464779730386075576561727026780318874818094740198297610742208248171047378279827877620026658855715200362928081002037940372371423100059789092701480283418227600390178662475313520368961742226483769909391912027594020766129354911235648987720086112542983754994793837094921704825911035229046444844907034973633736069195836063787138208243332816402781555233439176888304897792066798854282339639998368268893105876401835993479129835733145450832682129319365540615877670880400738919421017943998662483430849921140290533767875887164022597258226110560927053944080494999821820936282491293549024914654470338053655886249673376668154098915533754013542696286799750790393188584293364459625142138049539764241816749393705388689494954157929020881988007817977989807346340028873392775167348663003061696379898501173675977924497986355276884617545292725625586716219201537996746029818679083575742542387542032654857447658810881138729649002779480773200659982350442001674070101763603747590208377013346128128020282777288224772227439591463495267063075886913213560915033584002999951459708484192829698542614954499521344737527455739414431767500723622416171515773602294781267243619037319341507856522789345683566820316445862647814452765820426621047384466303765926289809260682783150896434744729212182146191104600870180027194325645109721164203107530082157752559195497611131749533822351935541758852275799275477903531358253955504801092368349959258867743616642296844806889213972556276386207812188760604946515517711232804814915606980576592416101717029582209777502030906448455541621156445750588938871812344126115280905388511351014099392696155365436201329866099032031713552585098677087277991918883281888872852608518059445880116322191940761904658663856986210280817077858275948579916172649706712575887147520747060326828840838493390290303050920702121721085325304108545155692771992937464822059397125008200960969086558226155833650033435729118997913631676344088515805520597915788532052168770384550254394966285447895621419887648490833913545867456636130043843356272280284566562276088)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3049100169323353699370675084865398802060288,2983765954874533514385707160238499305460738,2940209811908653391062395210487232974394372,348271771372936963457483504523099313158,350930876480842275751744776046918571016,2918412455503597612644984853413215176397836,2967408469316297797656129390274429104002063,2967432401262328468139465179081774431310866,2836744687442572381413774947629590805648405,343619473387689757902320179812118107160,3054520755248058044302753289776961766134811,356911753345538916631358250414921552926,348937034487164901942389065456498054180,1366734175297402195261932015607700364071974,1388512248159575844715641113946952346637352,29856826167367814509814035403674666,90989004122527890414204376580424069034048866063404,10750184348445281331092560629594995633025979438,730414683503842707470013374334550686873569741094622256,1439801270833192471286136708969325537643461690304369713,730416145139295399929084812394907570286338637953078323,32453905642403498421548423659656247,294816711861425430090347493277224769497849762877,199138920914074981077034114235669564068797784888387,8207632574555659469516999989277182159923975239,659893331653958006471979160826178525357322985371863069931754394697,8533844406189608695457748047,167569943760169691355388315489388389642125687402751720526937,69691375927705657841269740213339,271180036964486970131713954655714939996,8207183557138646914501284957,536106185865892761024736409835115622,1051738321682768973370478,38133128897534620452421466362975356,69909257002875334939249959605380,8615847119681389467405227141,68344497162750221343874805240968,29856974733472189069246165476152458,317876058045839865010221306329915910777189340299,4599141441955840374487616624550612145295,565232676908339335781865885956936875,4481356459755930396146809793182886368436,30600755633355940208287539752824830126945647043871465400009338703879653777072024458437,294727530660697443936856554168427346972708541640,1051739150345117590459594,8534839054684247048303482062,2967408471263488363485682428203099401065681,104664517549140846507665607831056818354871584518591917190354132,20587004738825341437256517154233425910662191974847714519,1017796322570415821774348220733730021187127873902843096,302800885030518934490425875743902335055289291996,294727530658702790448706479212510936069841196255,5394935110573593478519119002736637102734289342815338763489,308732605535059109712176704284393441340644496619,1048517509072986083398893,559878120758468183801602772959040755,1393962083591657975272665940582864705295605,359576782283967649014792691971842217207,294816733641491566429422697041518065763058029820,559878120776602071095822210579633405,38944762012252738395109119047931135,8425041082045989695397926144,3010980567156293577258751758876491555902722,8424816769656296485252338947,8478009210553350222332925190,658560318515705160008296009703722559315198462221194504,112692685562221422453917425194896618833640752834509375247127821,244587119903628209580067151134613476625,1041729107541934894617874,1048517509358860717888787,69909257002875335211928843457813,2415424210763712664900197061251545480655434357511447,8507248038050211569595913499,38803245693227757678421519348375142498997532,8507248038050141200851735838,38803245693227757678420338630653635521320224,29856826167367962137818616701556001,29856974723800044138110248872809762,4516266421989107470946059719971,329669314529093158654852810641228862756,308768000409546273543840592496211931698878584104,69909260629505039838295317288235,4565774347430590352562120299820,297767842154857184562441458645072876847,13756446302973850463474716114629110561622202650696199542066,570911811031784087508575155484431667,51427535058807914099621279434855414855743329600947376201012532,266530984253911661549220007126994261301,5437342174301557785908100207926,4763902792930310916362976630071,38803245692984348953718776250015560152552763,24978228587096913426003109154791869060856255805,129130599742,38803245692984348953718776664379711219471679,2444734753725736317776385993259233131205952,2967432401262328474184094277154920304842049,2967432401262328474184832146917868686906690,364890610667323539171432352405479232835,368881539929346556247430472147964794180,570911811031785120832488057880515912,570911811031784087796805531636143436,70581019604872646338391249360207,11419293827322253826093745420911149172354454865,24086198779155688579583142302613538644418205010,70581019604872646303198287336788,2603980011265027247874289103612081790124677924918616,175401517386083552689561918865833988542398756394330,297762730888598233683335595109912679771,2836760638908837119493196089317221006218590,77833928138352648089725849784424674094278505141601,24665990914442893041162545829457291687306368354,111085747517962432178375463102555456231118549840726582411826531,9278160914847124103613942338420394472792659303,5546280894216463989604055258472,38803229741518044597930287319503132826178921,36707063115275621959351566169146685707621741,64551321932919614194987965715822,2480176932105460650536326337691348284594528112973175,536106195769413075307653264970978681,313862054662939795986257278021062068255519806850,4753999269073820604871717426569,362234994718233369408034506071582578063,8151539913789796376506340754,36707063115356751597766172256314547610162579,1393946129691256450800331182100938285225367,70525617059532784101078759544995407638872422356381,35536663516926800410136914683991454,20317609429012212009515594662793987676847850923271230883,2221506862812869276928591581545175930639780,32453885830527166342785341260567982,9144400007775491243421273071796042681582359988,32454083905769155516292615970756023,8609122225337674333951574607970674652257195450,50304015997444788772225822082623474313901566018331211233359503630634373462186104293,568949567130793450269223302164747750,362231911494812392124038972763471189481,578199039156478248738738522048009706,578199039156478248756772711766791667,8615833542823565050775148021,36961719940942547579719245673389986001556983,308768962958697656911350982011256756064709875194,4736604647715057388942800685714453140988,536331471165347834514038716812334589,2464382518848273807395044975845651825894312516883967]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 91382345511947804665880428020498352133795087183454772827141376711925432040168379735778338893747221202135902538566805988279798433950384456698181170543918112692841149247908395099635489539356275623876124696534420048418192793110754545298674367467379343947648961207722479086720423491992580956333587355697291809991193229256588291769840987806647133676180973483287799034901565516193696067724463930735363030111347442258616713738778916308539029769444318231074018922075816205357069244300368425678709962865115324598531402955803954365676742554969131854024609957350473651408612875530797169414303789101755211327405777049837891026662266865169370296912662768184537934603373958121107248798681285544026673947462546971078606009781764276148905744668434927374736673858124961076838885204368595702320352660185193670116113405925656061105483362948215454523020464793762317883435968818546583625478691280522040876774397147294130051645684343381633493446291220375030240819337283989206803138842514739473283150792770108548744153361723007373834682133477858654861133740526558493365917204065923986683563407525176303576824625557314341645431393431288874801773132437654310711596004533031986376226630741996636193283090874036259878818858913883979211548035603205988433008007459869954291868887389718989506739967360709422098334233499236581484260619600080269852691175942423783642711096858467566475603796805075011892933290229193827997552101381342222503526323064208877223491780252328897025264306424490665376210243018002930718327875713061178232844506508219468352984768386853557011353890052137582936939231349713092134489936635307323142010387342629823275182050128736205899336845738015970246910515238616042951698298077637771505290706385268478430953489936069686288808083302352716228653117184391060747157456800228795453538936372177616778116683960257059967181856594985690243640378504718411766063660678786332666708737280424651265017957647299784862986218794786763839047138838739372464061364185536623036634874834174657618297998525543079207197812700568259774641860117158313060421698887266938412414864617298112536314781325734372641678815587930148537279087091449097142295600117853370994030068794991502607432796715213992437810409153182613360130191390734182742415067141707569015151087566262505334000142747960787656102538775703631846978634119512434113301003403096321547303227083540493011115370434484695416674042402306931206566453283265597733177406211697573872873035647539635842203906643759637189241553719412709743990735945714196817363608540073671417234628664324778188211530431070307526834385649488621334142882524702199744243742553860000530279101604139998914757250993629733270231086413067794707690699604995116310785544653213345201579388037853898798215643895587887268016814314972536446133318579476141145539619381820917254867110714480494307082087781055862884474077111868432434787104221115071734249627811872620069447900612691398785115714797040915229754478648272743610273999347490744239472766820517865220082532363246179425196330785210357142350308369397358779301348664012238334999312153938256090886753625470817124944865444321095735456159967475620266164141105288243929244194350307546995127371250275400590333961408100184219179746151086513852077709503282880092357765916740848810374848459252586121743830303215461259647738599647368853723401799052499816932063892434631598631961033323295788577318500514819364623736919452990814137316558862094641226786541289283069283397748815156373521645241345248308)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [169747532535725767129959077152423266766460744728964442985988,123125231877737223694,646592081830620745672399137192118480239391419050759699,673538884714803376460782331496398530783935030002193941,8451637450077722649916708430,196734181413226304626873256484921448026,24309206231140994860516101056755233255442978395,1040427758363174798428078353145077777202143719980484389121159849187905763189842888605832333281395647378317033707216,69235817621356081910089396623065,70580937397474190655024633321183,2221485593217756065636497792787388205635297,8533844848983805534307718882,173087194133193652385555768064888799612925465190351770359526,70580937397621764607614309734124,1344001663643647761019131606672297833674544067019380466,271177359656683338692977124710313367284,763329525647677168135634400165357559946643288877799160,302790409756199321462750874081383921172374198012,82218611499865082383973664125713345322472971179774,4480842665627085582181285708845841225471,1860304876242477933442474120970384705082980071804731204418248390988079830870169344,285799435468286850366381116358019979010,2221512845718262144488152022644055622817540,32453915545923812704590622852650757,32453915510864815857366645963200262,285804384960600704945160139231764879151,285804384960600707011213509676953442097,10036544168538689185531677331988702395122325301,29856974723795912049418941108754271,45515866533447165894775914581727077,20185907669395317475013676685448999148990704952178480999,1116259766574156645925005290858644043208589,69821928635364639215836116159625785309867318888985124178190353542087981041880385200743470918687859709842274668446170060694,227087114043296522059937497680371105820960295363877572680913855526055722194845,8073828106687545720126447846500142990609880996,659898153056634926764460675364199457749967191645405302810138285990,2967430406040942752696154964602677319800766,8507037007568299095548762072,172890918416726558992969200200236131078020333331250146823880581534132063045938201370122700030088139016685292810115965460267981360571609433027087800319]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 50146057139389604291698489676414149385770992847668955851972546979488791775049992073271887399905119280218031349569397662448174099860971216939927431880884907357442766733980980196239038564238971919149139709255768064698287502104892526699387585509613441201820013437728087491266766033702935894465853000902500323194777172302898406195441058032396134146151405960885572278041867006087955529123302877245958467224464174326853584581103896450177182016057546224467942915312224234626417651693854813936770395397133812835099927115917232510796181903487598988266670542747355788892782622756296618792649068512501329335371857010402882333523803386885176503653689021353292011011742362950759155689029435597778315707067782273360723530526796113529921648748638994383813611860200427120665021722162317164468125717107410641716249229247085458528191427396002453620885417245827299634486411444714694289930557485464492999648320616599243627890895929044078826190731569394499706274000754935884587528154401313548684554777632878573568885932219569622510470973567745614256366184296753424833021708827001470509662287472439604184737602334730437444122715125933719092732810845218031785020332306099006459139704810664036130977767640435715262168498534761224385086413432062890491658261590838891702530297211404362226193824441954924125991493819689085284906401339831544426122228498280940091456507160948043200802963059737630516895300401358321672329293364271038841280447633627057518957196952858347719750968852800358680064160906283659615673782002626855434106836216346642817137093255343103256601581361974244551380145663668830772676759506236335970015538173613808346911196184012049842604630589185642532294127269235606798403695303899787494694071995285118685368398347216602222228996213476958763535868748094304971362211867443751435276109077071278435110981459358162455734108444185715128424899828559411954489891363097441095264042012420287055153149187030448398155692088225417215403283458619511241399074003624918967662703920897131420927711050275956207216946696006617351945015476731856727558875828573618697474445358095788001002114840976780956362370868629941842436587627694091430391444931659870745009842674329133136862368948384944505060093106704727401837954416563489079445418938893627085497655433130391432762066954552732527307276202508443501365347441599319801978353368652656637521340806503763807972631043354897806106446772871119258102811014238566393520099126983881242959234022067271191141958883006378440639183468409715577847203236963357377210446010592257001163958651083422501287477652176465388755884413776180478165380292722911104450802640387066825781618079993130714188372768390501575901948574091922252400840618511967107379412016851305067653537351156875769476463223511743773895236695097293179213675381207882426662638906410507311331289917659179628519082589673901614895683938906658263541477662787060384278664255097662804239675239847268579333507911478549629520024090101025316699341055000068999780324114519788318588140729934035453885998020446747030555006058347517942)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [80390663881311664796666471794736194827880965707790,1017796322570415821774185911929627829851608266529937423,90989004122527889765097938574527782651182913263632,578199712603116866558250497722914912,52814989166444347771877428341664766661352383990373688262359629807859869164875126905,127005341597067236136240033342905002099871059567930223281391583152820462394932823141479847506310615283351525501,8615837084598515163938789502,5517642511820844988011980219492149593058951257044940593280,129097012334850181354828603947623966422640492303620697975772921714724298796789400381075889749525128283571722373,2432231875926923398,559878120757253355600389289494288523,4453598765664889211439053914544022591639,15705158764719248977612222453091547667575808622122337300124128214430920115503997831855381704638463513565361,20317609429012212009515675881577383887703612647507335349,570896480361783624690214555511232696,29856945022911246220119567628671162,297767274564311812705121484557294508220,3644650234838350151290476468413,130748331338363032900231370937004126055831242110445061614013548179004906371413008033918618932826906044074662085,993647065318701523972005720890430553252880068612698681992489516413760647993369083248689154885531476266339937654987,265863855385806542224169224209858533597,32453915510862602248077800548440295,29856974723800339790471362243762562,8533844848983537252933605801,38803245692984348953718776574292325509274029,30506001937268728167712695024097711,2439314165528827620513425747496708022999472,362233209648263652449639572422368467409,37731153547167944763902524271781007447760450106641899909626439525590967134306954168379268978712929714444360063466,8247370153136366598064920483485581945583200686499405431128987551162224511614611579801341250010337948567825713157216750,304319680412383090877708753315667681230523100167492762660824639226584627084686615253357271303449290167150565237037366873736282944586226175]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 34844390336190140448097369148686303348776192351903951012245564701069375795583486560654351469393241329628508556482592252458784741735142745252866208646747017728973761010955433086061995638292558363495265827866261884868806040858168343713060599487305168417397848987353022785284952787411063806272932154505282281265091605455016617164641022952948016351661194626847250943076450424648634339189219437007278120270142151003940759216586003346338253437835102069289447608340421578095168655857371733573752672563332688284275874434493864257587815282905033975867487965743373751060690532139280731535734225660341225582795592571046404624802298469219091775476543665762508775123484732157717304333893464432622969511940572592567724562528373349115650917044911433564805434800792577261279009873436711603357618582989250168830718784530945541020307532174351022688135956121645444998227617178033927851732787686628460294453000588499675656552987675575726929241176357695828788941241823968885744823987960141778140654864703653926474615057338739351423938260276791558065954537212588175964032573914338925224689298288710772762814995937579508816876300709277736718983106551549547537565480596790173538936422982269873798901387508037586598773416340794784958561258601549031217464145759255740536140112569809517017084909874820238946532773880895248689888779867023094826971743183381131073245287262695966701219116119314404060681197136557735604864478716944436396638844685813489004639602768952028459125584031556278612306402690533883751273568869791931606937883001934398562832761944082514957339628912822413678885734509374059764112110933590482828768203328711618095523142297698359796216948344159023822245352352993700824748654608729080503815235174164780819776814850100973626726222852207056093586620672773548896905084684834950873736256751115069796598605073277860825617900213315596362823699313094375364713082351765360856299440252784562006765254927463298111643714430151644479896592300979582378781673739787191374712833361068066864078868645931791219386873268422827077733417732828155338898291935875742491986305075465965505159925922191769867707123412541460497766103471767685999469335500291754864846370236022457535582407271006856382727375385796632649173172005050935658004213646304585732517585793290085036607687484227557476127641141069515572380143834380000538049341404755259337043976442660699790973601481788599203051939830175778442672052863658918257137868503574234930833012263469414522385182275746938185959638429534877079275990587150992281820165085980110716646143362838929345984406627639706759711754413398338741104054480136887755921210882273188019729748649241316866044497886234035204430685902224182684264463490889582910324446253425361873203209257593174483917085153218080697028520017432016217678770845504392074736067642745053617047176176636785119341364836538680831644411855061337163648759129832561448603817672858436387457998416976657712882497785186522480529142923854391058822698998431294731972046615880036373766717399719195239205011319653193775561311780)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [24015403004544226639020414756756020,1312278362847324381236884788419064779250334,4736724327756878534389499069343697640095,40242836246231619887547615265856160,2592645887537681565016972655308705199498655261388326084736987439500156738522525922060019361468170273751131303673472326314,294861819739838949280120990842162060450134334127,1047463881906986056547891940016779123737529737725285107735182561216176081349400867043529874347944330287214437178032,5497676998130816108140970030627165629364688720855348282683140351621032436539653687879671386591434382769323838899881089713,5588459220407308988246060939017896515571592440134500671806093219624414579501183261128369856042689228405742309789547993778,46276480201696846506644056345465235016957645184953076944019441022922676868837008390000137896376372865141539553515831755381427,45615424232906597907692141037432463977129240501988795724734792227648271077600697044174948685936657580293948341490808397077172,5527937738889647068176000333424075924766989960615065745724124640955493150860163545629237543075185997981463329196436724405,5457329343785708161427596293564618568828287067842391665295161299175084817445640544213583177946432229153137851837806910134,5568285393234755014889374070486622985303391613628022363112103693401440769954176689295325751720188151597649316258510903991,5659067615511247894994464978877353871510295332907174752235056561404822912915706262544024221171442997234067787148177808056,130748331338363032843188394992241461782787491502547659547465539355343244158358797907187725092101155675781044921,1057562725076209914787293417586244382369165443861372262787136733853989072953037089814451866104873541558608706247354,8497326629963096545625658611329394303679022819748615234661662052365570968738546134017464137922385060239829073351776955,8664553383749383722327099203499043725248676900974560160621251830074238765277985500241547898264805196588373800841747132,23366871025121762210432779341535934,19787841759713367429142537477971899180761926141192542913,1048516986879753303562946,28272963882778205114601128186436469010245908616942985019945319237927410374,15503581737923246598662052647840387682544860527371218841983129195344178847097783346771102730244018873146057,15602130506579069983926580108185399230782212929249543421518728715786585689429710428367861339947969586240202,3644646609242095474844290685643,8497326780691825588493158354392543542932176568898866322801298862062994410175756038014720497320467246880797191122819801,2967430403525418814597585341019595368930011,35992595757355279197165471851247510325664477,1038482426398829167844062,4391782118101368126008310622396088425184,36711272116292271496048190798925451820636897,362235157135993127840170233060392803042,69691383182590831029883487754979,136262178536884356192017247419265719012,3723877189607999041707190262501,297767842471780715394705284837880634086,29856974733472189069246165207653095,9501211930951250987515362374830701215941925608,1132588002300674329054288638551384045656809,1050918240397635589228058185174552110177002,78929697489089446493202874525394299325316730723052,82219102138037521540622839573171318462059268283117,659898153056634926764237640688295488628917325199650208854515817198,9813313462074177831624325170201833363219520239,362233209648263652449639572424784386800,20771574463036098655009667813743345,1116254448688469282808046657394658097765106,11794852010665512724776031919876714806590216574301188758259,1393962083348150193603015755314243567000308,27720594975988344978019713341515456845696363917570279337163175709941537526,3735443802899895044956975067483499771355669805160090991212077330854906504267176695,126764632968600558328,69017936546041208619382311557881,4536115777825355249546074102523,2874825740861632717858489833845911640447741,2858492186519260925880787717427088135920383,3010985219048204716938787332682023693622016,2923821084786264716932543426334345320831750,4912455596463262281318677256968,8073811773133933515080201604500791545171811082,80553385211664795711911521978771629424676099982355438952160012,1017796328190263517451947144930920323470850181652650766,51427535058807914099621279434855414852116256994198309324036880,528804429274477479485396392291179282,4778957787636132016921345912543541832024063097811116619308290562816589706704300640659139860548289149845067341990958212913983232788,4912451969686253803995791792919,32453915541088109462127916481747736,8533844848983805534306933530,8774372287066949567979821940023436522016713237688009624818183759872210237800700223402014761396401326411360497800682269,1060993964162268605217767887940852631269109729497185331934070226734318932052092605003505640106747014451431229987619,130748331340550350399053687105830536162598529535214350312040704984820972830506890869737001098227647912863701800,130748331338363032843188394992241461782787491502547659547477513438614708169144130667286741091243570515201334061,8774371986416834353687703215951943997503691988268763351458069933655001148508636119200960835042957295426733606642490164,2221506862813077259319000716537446445882166,12848960475441717924639210811975569468245895325683843963703,69691375926674459633988532280124,8581055893350610681086798436656838288963817612014824547792011123185023554448422972982676443370248163250280080127138623,8774372437392076608854361590383444724470508192390078826722097796100982465102018542625713490187703846543488666851973953,1071090348725613314264464765026449991149797788774942199058338977273949494821197829242012538515083352707733901122371,8663553843714225928662206648152715196995058575867743211284409166320214102988481240994661592952582318603882898886073156,2464382518668588766600331422187510746964662799145797,570245937191012102962794754628167901913139680555233376426078142835310887358012612194254453544359822366401730761273704645237576,51428221709610096115574530390951606243140754630656086194428757,294816711862090774274803604225770937489079507799,1057835045952515577555423566488880599185351834980602230951738501751209966185188914375200102018321320094733661477721,129500668095365595880922535972612140315533116875790828632759017538067036066523464008446364938156313569273158490,2439314167963033696482015632252418683575132,7282936671016809591081694409365646513342634833913000860511,69691375927707477293315879181156,37731447148589150543988620143905372267984842843264135361210783170156905124205449661747496565084180905977322773352,43893620459703576591626394214308718,130763225647460334246619917945741320771283281208477299593234214785193923259270144938422535780004930454229719919,1071090440465561781622924682010342671684325569891598447357323532273275526944767285098274492872861291435624474188660,2432033963297250166,39516438480000341314635476793018238196033432589048079708224079350672603420091565355717568356737463763799328051347344323230746670111616,2967427747260402916223941404964564476468098,90989004122527889765137558700414012893125558770563,745384844908838507618057089486756044506302605077617540,2221512845718262144489037520402789209742213,160052627692282950209184816284043284056771893402504,8774372888293900036840692016914962682844690666255453510596740091324027274645670845972941322519431942271136931770375051,2967430405716394486055687212578685037157261,1318096325729566054259238953730192214899395634819865807281036178,8774371986270032522665896342109607182621579764430575331101149931434145718916037128623239342190125845051397908675533718,581401256672965835066869843699026904177258676821593780437639405723637884248607678820856906808217290934964027543071037130382231,45200257737617880965214095341021518749782151817177542351920042,2439314165528827616885910400875477365431212,130748331338363032843188394992241461782787491502547659547465539354674221802402879212941653543921704830601632765,2967432401262328468137103725624361966476286,42594258618154160654913644103244799]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 352967010878689004040752715900948997332912790433696245502667123019793116012813421355476969945561440158647769200849103494263312164337653898223494947498392869447332416661188924310660163061011747118067610711659576649619408792772543072457786585191442913064034454552956562997259947112420932610110210131726187389079344865299960167843551144318202544688134253407539587755008996292661187273348576446316282323887835853946191394901485657787772286464640943000514883139084052686276185255971492622351122101479617733908400237092735831961794430295809665823242654124057423361530427326202351523166141214454840825653388374158242897970272108725985368444309943600065496585895465338899928522307736125053463837447776821480728277603379922967353983496537052387988841605070229085864308305543532724671464867081144969372764351421035395295854009406597793691894748317639217405171388831589418298965211408248931800781919242273923019059554468314012266915762152085605543455687575769343806092977386576590757855491912807125573502177117022179834828664645711382989485958103630098879891026113017642245337635167513910806803639421972468628357879593148804761630073114992023087360017003303078080735192372204832794878839427826963027422360549724524277662078404547415836570790498167016412140870215565233644537787917014641590031271257217021916552428478799815309236843622298046189932714463812086487489629352855725075500288731766652835911222033084648529313721208892050191819747381725745112685954127941913575420137747858829982423548229557658474277975133527714425571041433880680896059821498126216616072380219416835831948238139648628934632053231452859685458943128255663932076335159760966904451919771161446141675117943254895053438168366998252709829578639153575778942013855720229320909963471391055464342952649018094116902367913274378805246037989330744266963237880752101366263363937560796571637707045911273328449545790025851000222968558130744417491367879989799435331665213757847302304334259548291995271961061930731062422128632032206092474193174789466505698135068115303051538106464350273108664313836258661174754154418051927317732330465734781599854287619008403443386305689904899801474407586130966870412978779338327951162108803424054905385357379378757181680954769168695406069647886247198620115643777938225406301375612844018074598395920233778500327428934546819015779389669304456948896212721278472248548898597025115406677798100455621301328051562360753748841141629513760284020978310399892579181501475529928659782413844267867422004165090229725080752591499538855517890058228040554648568472673853231232458696237562175994398781201833623220641531680427133943593672957891610601049762040721605498214060565709083440368335200667541909070103433499323510510825177122576085905149900996495301039197177157487494903334466396230647954343793855818020489111436221193319174947857336860868770288634739721310327993677433064724260826972326622979119446819903357989761515689852166076639199002373843851209912353395897652259952014113337445700887730365448917771147316598368824169585136938347473311809089416362856204318449455526765476125512217795346554749313574843336028195862592795237549307617151998548211216665301805806428311693723024581920163793862075711032190971402822361356873476233523443694724465576232284938438500692904783027520794003315508760642348985)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8207183557138646914501286941,37731392075505137653734850421320195371717129897981315795920207130576917220323452266508179934105218933811390290974,2472506591164683164654126553410762443638145026202655,1047341867729101255673384747502327880259205142071063508743002782187586724552972045895364316468266667680863858301984,3010979238090566973903397581733790868413473,8262797686615782008771681314,2537312165511460488272640007861738523434019,4511928703658983461223597355569334295589,36961719938346082205157234509979834155899942,2480176575309873022311960132908206816200683979643943,294727699442745197566566350576340563532770810920,367550689291269701597495466811256314927,32453598575241921600385743707184191,2415141491901328809888616736767708246830924091726916,1071090440465563968873649465022267044186552687512963800526754425485711952715373695051273692248784514948801497242697,3961619713264771834852264877130,24621416663920423534979999540724736159853157451,2221512846935236456656227658968276119854156,297767842154857184562405401256725060685,196734181878692968323995854476166863950,199141017445507029897238936951423518152067944717455,294727699442745440975288636500763532094230076754,130748331338363032843188394992241461782787491502547659547465539354138971249201448403331022242768683082256063960,68014217537519886914658195266371718648727680416455593311338231317505402147435550525579634187669341074989361108747221573083,557336846411164883379790220227043439162799146512458758186111770461065992521892336577522338880975374956345872719364671316008415,1037271317134167058792194654703295203085818215301344633137409918501656612253280604889791975163192779482262921125353,8497327081323677926893024589679309939903541275644618654838086358069453928884160201395725665907987322364993473517559282,8497327532225501351051599416758276841409272699360739282031160815580349952374995712808096572151744102060716906942406132,24978228587096913505236108552782170700434480630,24309206231140994731761874490338382261711117816,169496123933995178721324158484800249340,2652565445108920840708225201809904983628641595729661506910043696087631267818060618335426515645667695039337956722812005920012827810313596411391]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 31963713092423636040147483438855775890328594770276620788206869037973003502898024293697354845370496247430737280312418398478654289478251157269143460668774543397930052995427317844542972533325899005563473905023322391252555630926331607446024499095518669949680632532731701994487999701801562490105924174718871342725794326045383034213189109420958282096634127026080321682890122938379012582354117508005286602008737041176566662027455588657069774187073608916477586981447712872631144935699400511515378087755089039453405233550365249850676594464752793262166814325623243763712680037709037905150934954685625680572987435303202219363780876693966422779813783409399568177220444525569984564566959211964599461442310076743262432302648226810906307228409508769293639966936522055471419391102705796484018444987923117947545362828378300329477422496157839258667136355334952298758785307023666062257157731281056453325910015929606233366711559351273628083711745471001674155677383108185726397753260455326033138788963730833283799350474574241294947792226857519020564618819658855733977555596881140319584513086615612306697269187629705370577254518870664580619351340054606191639479322784636209147935685995982398350403514289850884072107442063269911497038612326244307043862671245231586283415308196065047154418900978671318410787350417348808654537669378041401459354996810048608403177889239136621915590594607498427729768807593950610701789729997611632031226978306976155221507269282639388618516295099401484829508499816021667899176384149422115197556536117971104262077154565333217423401200938154807338561002312454237530020931833707865810132033986051398283312892435364511405410652235371530965684075646618211323007941387757243287323682419704999992589031380007960019087382916343476091347491011440394531175205964161606624349925808638828311492835470378317623543539701259987213818308111109986363521353860017880365740321315098171133036802928852086010368003382898132135361653606086649596744848829238113449859376086176071313114519135731736566926036747744928574246624362798202672901060553120410698762391942644372599538504125764192923689777850399015647392431282580995907300821237818993909004553962648594738650032318504202647142251534341420536617323968288272582220356479043808150866754231221381582151839313510453250994604054028551037076755901520450097361734544425417781800756228078760923410376460525155103216968861822330416782944334217502049220106227826102628645191790768700299938480830991432350649518222544559362454322534124465239942535343721077610411005747691820379872676886440634617723391888382609729203395471644062404267328701302177033044378838621879347163097718870792771832770985242739125202679449885197823638044484457633759385992969968214712318326336938203236996511253640671428643681876329833012248243278679542200264481625571208325212833820220476153054999354536891220403443497534048335310284617569223598093436654033438982295283168054127972607152137517900374786394824199768769)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [126620033833955472402937221418659281896282333920064613720206257510350282259957571214410343625852934854088433155,11419206705730427991412986665017197179330108935,6277775274271529486026292691883628232864346060318474870281,25124363740357855993860415250809377011541277220216534338452376910260223368060121102978963722783081421396085961116016718845345651121823313,679722338041351930528488045713699094885667921585451948621480270515653775455519096795650967959025032102985369781378676,10878490091313312329291529685756189879276117423357538518593830755957,297767842768886324380366606657610850100,329669314529127011824483075406943395637,1037271317178961953635750738914444048697187100863777543082102960084393525813270619681539093545457153953384429100924,125409066560338146404905092082064978967509273308386277869540694211584659910789891805896565343079839796308320173,24309189896257343234546566308636460586505183150,766318296094605451030053127822903878407445277968179128,297767842154857184562405385863562272697,4331969698036387110226195606803897753530,2439314162932590055935668003170852045594556,2439314162932590055935668003166453462212541,1071090385423837476666792186326104092342591332078867044277599828621588902972840063287068259357700923677350882811838,38803245693227757678422257218138090881064897,38803245693227757678422256947869334532693954,69691372300930018442830211555268,1067783582414359594932490870827931115356851968539194434842332084386539985467559612579019470932472068943175328309189,23417018484317302098922030930371318319526551494,130748331338363032843188395356551180908284697450605603725081432687097840858715629649558397799444774394456547271,8589247504806682855256203208,1067783600769067757079596376346170604615252827746079284680309551800070581848635259896312435484543898896000123772873,69691377136633296910143003402186,69691375925493147428529279967179,38313243082525698008399644209923057177960396,38313243082525767351176026633343068502335437,37731153547164116674608060293709394779795702064023156250784422583222130647143271936334728884748642881245508902862,1071090440465561781622924682010342671684325569891598447357323532273275526944767285098274492872861291435624474189775,312791306084556894804637453518569031305236279111051009665420384085422879987361209829184508874717814118042596620214224,15446731578091173353535123325427150992173398627316672974320742972583758026944981873739238378884483678219808873059418349345643302498705361,316485093693564644167110919837488427673175691087442149015745537042369377606637631009121968821155489244482608914603986,1071090367073602242185036857913017153566493315147462112404563447246006355694847104397456598128293877762784455925715,38182532481019269972848082713725251813753598304671853362208610087127367493619575698287692182562269160407904133076,169926009055267284228049351424971886919390199192105833765081861136905821599536095385898653799299070678415125816448461154979782614,570911791224741243513593725497483224,8262794439988825035890597849,37731300335560498050874383004059164212166386908891070964762589452395279638728885376279216855973118868554812334044,45615444405499902315158577494722423618818175002452604117774344220016387513847475355194616145354216596101288786691903878963179,1116254448688469282808046657394657829330924,2221506862569480368939064305894112898064365,2749631080396503214793483566998786656706544,294817076648111183579625786697230146648003420148,751372982982998053601641094857114965804516529821196278,32453598578868994207128212440457208,2432104338483879929,309096014802713980235375624983318229366625057907100699339421690625161016858768277626975561703032340654016691066478589,2384865665212158215223504628667534421499903]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2306788378131353330077352823826638127264446338468667792909275443780257012271429759840366168186805256467443992216002602078784541137699476842765360136661524448123893475081326974957797952074792352802193307488711946548422335909906376308853903350226353104908239238335582732280181163723107943128254103016349380012946817811224353302760303834806654965822169628663316338330183187260623608033941943905446573160900439030748334527221226502655240447751470575713562020939661120641170745028441950680568148250601128101176457516460891133489103465631522608643238635020199595171373430487428190344209720298473247509504944489724748060174562676536390583441483189914503524598949088540504757289142517019290355253438024409479988481571921362828746371274854488501313997936834284930421304791341167945974397631156018463900704474720578091056193417888353642874321915981279915637669579589483208129841936308145140536128990364886327043714522031218678874137880306620132458455600591438659159463307098003949309026046035405080329132139137139450293626912590361808695408225651962826456632869571394965198342735409748563904421807289675117381598497118565116294340120713292664583415422587147463466972906511414624005816915624520933430332889959294374455216709860252305787255328138687536431896758242099604321629578283586481260966219619393207516510568865643512196163734215268628344155859687822787337620118090041497025961260475824675014675464387475332241653279268740991822972718468829264988921009730924781135659787084616757396270071026469273224063811583944948546985887689434388457789849762093714420226454057236014423531937088675193533867957492333474396103491004439262907733873344977845218800060581310693356903272374465925910465335865513920319123386537471439213560832815487433535256983380307743475814471507359442022912231491156602951004520423339158690431968311451893500253571081933921945803455343997483154210272274397554229960501587458070938758873978574283255410972353119723000283382822313363014450872986170640189688389996276565023533926437805196496638997199004117433886467355076396164362559988752686948601801944624572859657177909245788411898844072384354765283150669459934851062151446942753227916352846073121939220031503790331485265607851650269567611625731589359899894766076641402358886793057229847238505593000481716235390033862675914823252630927106949513726506376485259038288320021855814365598818080180920592780558651532955862068703416981627367454952056394336949740725603434146568387911923954977986556484593067568013249703521902024985922360551467997858191026498085066824386306213366352853835509439267869734702881071538208600967190503325677749039364261732550199415031790088334996211475357285289999293691456560155616477864114897395652679824039006130987104781070950404541713864170977759944638348867711254766147691936731016037146811853877593514417530534428123111095594244288711420761697414148174113551358980504727756598308062874896917636362642954896839059309179535537603499441718539789009666731453)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [10878094591288314050239311403560613445701587535702645412833871896657,36348613544293647046386061483712875,10873576073915669069419865026592044323333050623279256045211143479728,562242375604389927021430821666068785573998062149440901452865477044116864501930480759345749115950780752361,126620033829854377293969074060460840220436793860027421037281484192051962372938909340911513769808847647170208237,421299992245110934293307667042163161484195199087272797823608660464,8774418581538372562754280812767197614230614400790295844464825131182307225006856942876805887911418330131222290046755319,323753693953324430054638144980725009327155638041231024772781329185578581056751893421252748258020717938725030242497859265083893045994299903]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 469280842642495256291179573292776002209271554971494747131072399543331120990622843377169719354823417296119615362761139304283288536144027248196966796713836183148457944268008396700104266202019866824569499290591494183357820963606193150500039216162686635736574167175972083325590033252619133521685315358443755190280788565430418262994615460147499076475217240539238940733978352081387770635533288722222231267047568432889580441123082887265083638634518711332465086725326639731717913477542768065993725216910994412165561642921237456712710561009891993496899491776162888416719407909853310794034505400646260059006285554622759821358507435487679991219783244976887097885106647648563960836257362073762385593947042415436751069950525351018469751940212066362339026782590721554184246577328087020249727291127343185738955199871959448439967811048792271573848781394992869162244290013378175281088277223071383396688615196936602772821924257259518700639875027349772251285399343425521350397658366723311854231545728694859733722415239596956179135334131813410526342001930398965953807505012906292155680401851216161307542214171837832817142639260429852148377428486383238082573090374080715520397508872853535594352541622829322369479066982748842742517142713374755053128690558910252546063232370329868139521426142959385827862031772320461385834605829095795114573952948046973346823611526151827650752867156483721016806158394829298317574581724816444976818659855432465758701837686737327042249212155154980423006533226818099390649728036849088656887962997766773155274404912412090935819063620173002983111460256746713527309042513246692477413764349880489011897353488742866209183711225315295650739076157009281910758944729791988935292826755474165965594311984393563233350749747211381070550712008793983123147433876186192740945166430118939528914009642585671291604844965325535100391836454856536715571341173600713347817033331281455000899089091942651775799810551580587955042947277171329802964510774139556653484954130254344175524615784459237939686206929241123367561051659246194975576183733403882568614877993612816634426576455911572581532632096987619841184308886776394627598440876673928892738690853436648292673835734667868649300273484815256922291811068440531565182141166017984429171952012035688219644342266634798425355001834715696400288370882221375503253730720393479407196591085768107688153847400598502440650550330241990853170338833075162186624569941184794507668562322133709483152026693118695280029837366558471780635346083370703253939658572362961537046095154975617475240696943206389924090379002028971249670210922194380568646165213609578096161175236033172016847756718670114125022207096384731691711583722284545005436368382030524253971567768130720279561182765341146148601241663755794247208832446054271413825326904884809024488162723300795439316295670930368172085982877707781917640024)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [32453885830527166613062892896101013,15960489665327518657615770873076350315281676208807087347102726971940792388818536179628801738871426724766482,665272820995293703718997539074444339988959108191665673270701401459057700529217083622789337319621731132179,826534442432095606879133383275372328013717583992560439783500616728450715254188671690212516835177443468052,844452400369518040563592921519919882238690747970437636062700529536161050223629959253259536781350300394261,575849366910975964215869139440893040098219271982347015821593590413714859533870066630079071079268291347034479147042074467083037,300827944173411390134530108377335118370917425950,4722653366777495269352516043917138961186,313862054662939795986257278021062068255519318820,9833251743373016965031367973716341791806109998480261653294,8136552010709007121452296364291538686904188513830186787775265755483113222179295693276562965805693365503164614021587801,1037271372231894278185183665732337639148381503374587238139414838631525093011189701701190993780960254353691019158362,126620033831768221678154209494286779669164712554711444289313045073924511653547618215210967702629421677065380699,4393627411717180653938403872850583855966,309093609858368443798188952622946108033056650265284657827271212602725460380654518853550679989607948723234576663683942,168426260699505926433186433155875943742458718064624514194773646716551956799539875326393841281314708995777134167777963476971250697809913412933614936943,1050918240397635589228058185174551841743752,1047492174481275717906103324787211705195778517091653387181543870168058960653345648808879524799799653360007769072527,8581055893112082340065819285421283708711110837349905445315277583622794123308687629861509110427002411900781827129975698,1057562725076209914787293417586244382369165443861372262787136712901901600177212854446426104284240171771159770145683,2582558973801189597470701609205921279105917280966989590693539473024063194799696552953868947040152339229095771480413807545,309093609858368443798188952622946411619543366421761090510434976498010394085143309337357909426540278999513451450180551,15203455942471420834447355382244216149276560030741775804306530655815030736359641780090065146145623519634399,15302004711127244219711882842589227697513912432620100383842130176257437578691568861686823755849574232728544,413070661113715801616034764821291304040026055230594803476867064815,3735443802899895044956975067474520305295908737630647551599868487982140454723134455,979703841342974566487763865778600591591425682172240562906904990288444194729338794337122939347903472082404088325113,37731153547165210700492468450983454389084163256248444961352225986803549231838110327712965397582963348308037313535]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 42887102529918008396138031766477201321402300440269365974734315877576944526747896645241651846900034121850155721231360502879143492661485856064637870692806721166953502497467127899948406649228559213823707180236455274034330318933013605931233042904059388907951858704392156327824055383517032297041071975530855170371569442723443292881168774493461895692717988327575194381810581745443796537529932168777251539711997086255250915545684607861182091159453776688487888040312218041159914193233878927159892583063955447663092242154607259890681277776509552292303873083232423030838060822822684778069986760960113407812332580789918802492565655154262909089353030092110218171971455068286875611836841182648379157783659665551162305256246060685661041785153845565903632477973336059793204808601023035758899538980541456607121684485775538042180018285702626082213956243848006428017568318348656419056011180540088613319445901306451838297568108600797447971698034459772388995744121686698313298488047776534171731975704679891309216889526936232789568885530215568093387710744685797856476045897610639155394583109826255208547772474664920562828349575831520917593595683790308405738280617776391996872739997186497656827940720082433468804614078496589985686876183960402412397677317154822298204701505089915789233022131630325564771121886809960189057251535084441724921870610596765143454179945962174917226424405523723845746632877824761425651799988381030382338674904466676990018625217588356485153400180794129817863470841762898294141915580083937068666443271194378261908113550806510194712736421044743712166053658668626498370185068698561753543180899198101616367330702036819170123332782907188229950405212176543511119238649714495426745841933089971604818943255193412595781431549013027894052591351634596297833944736667207135032379977248341330346856746008317932385643787553747834816880049543644879034425988867029877397750252229188576099464821345908981929095595318354285476791411622931684966624060580029638250642421980442828379138437287643169270108177576457052683035327763961531555121199477760713029619920596980092918260474794240842359827705182393048181185481612635610551551980253934474582828016178793362432027975428675088101607115347384962501963966492333194342567077548278255408168591630266181162908032027002979833215953673902048210026907251598086055134284938119239000811893641337248012229986490924176645074970201200415745563142898837016359656184041167392180819917128616862964551991800160269360377317127147881244146485244928825768252391743012453197588071904652259335528065436813228419010101784288580021972763355597146046904738157289806216463914883084528093644589970694610535996343258339183864922716922859657637691261402599624437241973946714898555405982773231215292242135875103708595187676186155464688004586741794135729559646099603084544409072584763332550637755549821723141271368025853148116673018844663702742778594813622610994910424818792081518502323480887869252414598157790364904)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [362234832399535420818180432880251020289,20742921027254307156744305593868638539964623924822130893663173807780111134328580805587090913787959807917081877561143034225813,20742921027254307156744305593868638539964623924822130893663170515967502937878783957863932524577880483670118372319299910083734,2532094851959754291594763866439042790523025381447461858445906712095955037536941195598665897056994893419794207046709126295,2532094851959754291594763866439042790523025381448014025118533540050306434010568405911937498489707169753132325794641716376,2532094851959754291594763866439042790523025381448014025118533138021553230799403352202164710926861154481680429678269146265,37731153547164116674583611882314723588869353852383220631803185600510579169137535476232831097991705763858115306650,1057713031819425398051300778028898438183465041769475559236739220700609873167868171573447129627398180744574391133340,130359874496331017841949049280318310778124910314171306027793145547979555908773052114090784313996633271963853982,8304979414635307725587754166858275412475083159541268508304714458459941899770371449517100945279018463511167462447096992,1027200766536992569688629242855676244896999097213293644147269004056960174789443459292651900812343608896423328851108,4605853704487807211252882309852871531844403546433499029119449420271596032203000686044155644707399695048221862,680953650863436385512507395152822732319881216013559706673421581287501027509389226202727423887091224041960370304296105,689573290969384407398767265102642589883220792252785350540001928897901333293202151622296784802022601706829487689278635,33137962532926097144468258357124087855595459019548788714622121849741537580677165288380221769239010222560685281627208562091180,666177898411341328299267105304935467763167082310003620130984684161694942137698331503094072297107687777695585628431534,123753841448556755790686716686357468254464798029188591079886093494229092263985756972449592144446745491481404591,1033814262450083684292009972629847903088907202840198329219462057249490966697514998664449900369288854650660713505968,1057713050174133560198406283547137927441865900976360409074716688114140469548943818890740094179470010697399186597041,1057713141914082027556866200531030607976393682093016657373774802899428064337714475404305263378061648903154572567735,38633434255168496739537429738300868297807070967990478732398148360389433424749374214339203067726079365391562417337,69610099754461496045743152718748197469250043983006686883897861778437129477443601379073020133003239321653215655492633863357,37731153547164116674583611882314723588869353852383220631803185600510579169137535476252642974766272164542229357759,2532094851959754291594763866439042790523025381448014052081771818598581190105053881064846105874957119820009172876449129664,82973918217938468082090823405683573609455962241726820371798653908003294242236590856658389461320284123053693183169,993682366795644421860162051306326348299471513536785761604312154665698392855260397047896471701215396417550359307458,5568291553405749794330881041836233351602929022845301230092883784666670402928224885009026142038160066349273553542628615363,70294112171749995631819963310655886196762696790202921987349579379639790262766025098506118967451519757708156076673896391876,8304952660038204766079622049894818979332874951870072112549259299533230358877462340535670736689552454134583362234459333,20559846276795157035301078266098137663782604088861322750274042803606471258303919853642167203029688276903490503122577598219601896519148649136104646,315253780981590527034997755030019687353798335537542287379359706229819612707435656379972427467435574106302061001942215,3066940971597864103830874914145908262282737134441529923264710070245907359618176524397110465593469984240957048698412400508400591545545,2432104338483881176,4764063618235289164397342498700034231400165863936541264288886912927077041851366891004228203643086153947466170805743459816349738206,2532094851959754291594763866439042790523025381447461858422867036945564465465268717638624137803557093239675546772642571487,32453588691065453448841339924096225,4715995392476623137150565153601180212134652217772275235864497313390790728212119226910096298857220536891712821,14800301888879416076547015771741896179214663841239538888024532617641548199547212809921507197356734238795081,14997399426191062847076070692431919275689368644996188047095731658526361884211066973115024416764635664983371,1027316615792837881473288544532147197381059023019156472184336227205514425029908298896943714018115072740944085361999,83274531668533518735260676922072608748960049607987085315249187152359416997451260737421742933113534517041780860240,2967430407257976460597788751643712367207761,126620047274611176194545496687685467534065624015290766558996679346710658649118751294575391834341407660754183508,90988825716566302899356279462981420495062837601621,2967432401262328450003216431404924345886038,126620033835595910446524480361938658566620549944079490793376166837669610214765035963809875568270569736855725449,1037389606670299491790566991244612483401928152021518931917891669892124434337874005864410476573060400061382167471538,1037271317163283740440506113419856404147918949566729466827734108946967150602358369511301782318282118038557391168947,297767842154853556899502839632119211445,8582055433275667102715714492620584069589252353297737647776194619625473383397700143131567693962155851856682580126574015,2532094851959754291594763866439042790523025381448014025118532535517866348292396442463348126973401028181743524725410342336,1037271317131926766569823409726661591043463407521816883272794830883339586068337228767935809469419211043843220809188,1037271317131926766569823409726661591042558560874389338509183970679677797367597760824108083165763204955328680666600,39404307808174116779871697044006793018719674392951024336307272018780027274446877528876011995020219023340710274923111990623403080001019,69610099753559527253550547570567231018130105681232200932223992443479907138367298553399833194350599427259179748626811430399]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10084398499775787487730798422657808740157909843673625737377035777322224954717918189537924081265111041126727862660635453629659635921478254123688559135024653844435191707112074799362970342539089489745000476508452688346234126046162693394929767017279498638828300652749159138405308654765091130889132126453598746910526213529715530319511683064245018669288245152082098074064626962572998900924741837718357806567902430939284354842920459357356681573664602778915603283154671541054904716610297031098237335951081158022738074068547538243994263827917248891055919059825420098146098838438037898364396268883929862017704584485260510092488344917128517735019664254723680170154336790396277999430534273314556882688033187402347711262021866291588640801605396035806323693588693822087550014953569220178843708127338667459287111905510391815002206348306090087426659096807276185181188355402474455103119229685742284974632077759185525916325804331025797299002930603197923565068519939818827573854051744661054139064586817803786749237155784396471066860959313990393905650413729108078926216125755473744341237959913113841728389718000177323656768219498202518912259398111127124053309871850889621916114129637628689855606108821922417510895067729300301614260895078702250495481514234971932125137574698729240134502088963667324622006821385171468660689922518235108871735614812162025080912998369879902462267351647792178286121526925000896023328184226221093897637184403800152901042005782013926966241596973037844529520298367965812918030104101181668501606392235564797889944081311150553993091732682741898246093762800024862349850183350228923409984344748032510512435036462680769199431788902537265238488536047164411272920104602683727728089498161003240374932338073368518108440842410021071558054280169262380787933881184376432795473829036451126029328120232166966873508706156542191670306716949125797272565170175337654905853074300216950822984350012712435907692206293187743142910343949023136718628455442110215017350945053374575203148745475179572688822821004356385652140652122214730950452479759988540151947235330617999893651987070991399362621578526997945614650774806538977540949479814243840440275305255633568018862425925794656222722854408589245131177229510323024067570774558115139754429388853176763356087706566337319480571218430540295393366128573467355349759996166007404855936035715518005793746813618847017291271844356098552481322144491446979730116102710421209436770050943072613126163381683075539683697494283735393282480846223060674387568641667633222576487372767807631025042861055345557833962879677865833510409869865833801676824711379114050489251499174474796359961142293828300572991502228992317737850596442138022847901211113964142528891851878640263960597358568409433738448223308949019542718870184457294007069322227788892620022146477968389574097484203512004302137165601896348930295250211223927879533280159351304186217235318370890471212106323216534554436166351195401651114658974793466022513988304412519648138948015164449039474998141894964897762216730381689486749972194893323068365723982914200406455249408573161168452712254573232997665564554972828726110401149628927749488012551532075108542837770178459413141692476240987453417000392720765)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4605853704487807239777354343173211532566701968332376796908092088363376324863538428797470854106848918933448700,562238001036109282696707311504172815564403484515519179566775985802642678971657632752225763382998331402239]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1178357206811625084934239212165763284810904716424555046268551786655950077126892036500021181707044639880883966905755242847462636097445370244532229654322378916391588544404963375035480829478077479078265153166960388779914051261959649082457874429235009396226825923428476078115080418191642425201652772716942172108655394706933869062084017838034221841094188486527021213583194685556366602274335673333206420687576649255479061997879512513073373799922116469710113752132273967133197585004949657219513447733953468511414774195248107589092245987477912701250605564960152453728212110377157342284926302897798169332072820153648729984753319342057346055449107731048926299136490430879280495563935245530477847764874894482717974515695054058537402397479795351710663409725055368992305168741925751552317983434140393143187128671529611922167339948352086548445667590509937018415356750766062177201890294595594221446097935721871350269864580869152363091148951302792036405604458992600871550397028580955283267011891899315825842800296683518431051037473186623975476548119382326108622431720368317145747452751707182800203784947867415629013393164120261895509318767469204317267928561780915117966576152394888867378694828892901204084058829057455532061557684164659991472593065721192677738283691403152252412654702737747268087969509007434598774196998884459379568318898466199910536172609274634127153169539778852197990168398578019293318999136547709380329938336787017887168652887337827253758106146223901275937603466645490255810109634536538704701238965745408062514484600762996111441916896943409889488107656300939116572963875952298310798520197751270604747833224758219324649445049909286133347292757039377261861636043895435377428146687683498054047550778516342657365649809741801318993431464327037702459158159423973850457730353913439467965329946865086726844728052177158664502734145139033683745651511737051279747231789099526662794313677561170520514222894391238747717648479625786589116449278426133523570818790138702393104062782290673391027605193474918875595847119051615754579269182514827963376540554858615717741660856873275394796293660649962608426858874149406614604545864001355381383421030066502352314190164261448040145556426561491436063481490589778661413082934351397663482973186578639829800990285007931148531592477664549423468963093296379780941066087211468514496477713881846405539608185400326336349431671300560453737786221900069558488957884869780372883174128172509477198157135691049443462947109354354666583262148280594934276666013788562108689040014498843507224001816240896879578302144201008826087874125824595121831083291369565949396330508378411674699305921438069688904235774065585142473339160676881095106058804235423699476370195920127639031040579291449556781676183389981208582132745267791395852134461726827038816177552433640038223467790857572222684902603657824978432311486628481256635802930247292344088495539233415711686436865991323513966300560)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [68632568485853183437181745616389386830395512974761405404638472811514788709282844668721817954417747969]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 2 s12 10240 (Replay.Compact.unpack 2 10240 49979377)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265649213067687950414150810521018393155613666109034204678676546056 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10241
  rw [show get s13 10241 = 3618503058265649213067687950414150810521018393155613666109034204678676546056 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265649213067687950414150810521018393155613666109034204678676546056)
    (b1 : f 1 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = false)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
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
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265649213067687950414150810521018393155613666109034204678676546056 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265649213067687950414150810521018393155613666109034204678676546056 : Nat).testBit z.val → z.val=3 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=53 ∨ z.val=56 ∨ z.val=58 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=146 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=193 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b4,b12,b13,b20,b22,b26,b28,b29,b32,b49,b51,b61,b65,b67,b73,b76,b77,b86,b90,b96,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
    exact eq.mpr (j12.mpr trivial)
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
  exact block27 (plus l z d) result b1 b4 b12 b13 b20 b22 b26 b28 b29 b32 b49 b51 b61 b65 b67 b73 b76 b77 b86 b90 b96 b102 b112 b113 b125
